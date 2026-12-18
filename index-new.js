
require("dotenv").config();

const BASE = process.env.HOTEL_API_URL;
const KEY = process.env.HOTEL_API_KEY;

if (!BASE || !KEY) {
  throw new Error("Missing HOTEL_API_URL or HOTEL_API_KEY in .env");
}

const sleep = ms => new Promise(resolve => setTimeout(resolve, ms));

const ROOM_TYPES = ["single", "double", "family"];
const MAX_CLEANERS = 2;
const REQUEST_INTERVAL = 220;

let cursor = 0;
let running = true;
let hotelTime = "06:00";
let lastRequestAt = 0;
let lastAllocationAt = 0;
let lastCleaningAt = 0;
let lastNoticeCheckAt = 0;
let repairRetryAt = 0;

const reservedRooms = new Map();
const assignedBookings = new Map();
const repliedMessages = new Set();
const cleaningStarted = new Set();
const repairQueue = [];
const repairsStarted = new Set();
const protectedRooms = new Map();
const noticeTasks = [];
const noticeMoves = new Set();

let repairBusyUntil = null;

// --------------------------------------------------
// API AND RATE LIMITING
// --------------------------------------------------

async function api(path, method = "GET", body = null) {
  const elapsed = Date.now() - lastRequestAt;

  if (elapsed < REQUEST_INTERVAL) {
    await sleep(REQUEST_INTERVAL - elapsed);
  }

  lastRequestAt = Date.now();

  const options = {
    method,
    headers: {
      Authorization: `Bearer ${KEY}`,
      "Content-Type": "application/json"
    }
  };

  if (body !== null) {
    options.body = JSON.stringify(body);
  }

  const attempts = method === "GET" ? 3 : 1;

  for (let attempt = 1; attempt <= attempts; attempt++) {
    try {
      const response = await fetch(BASE + path, options);
      const data = await response.json();

      if (data.hotel_time) {
        hotelTime = data.hotel_time;
      }

      if (!response.ok || data.error) {
        const error = new Error(JSON.stringify(data));
        error.data = data;
        error.status = response.status;
        throw error;
      }

      return data;

    } catch (error) {
      const message = error.message || "";

      const temporary =
        message.includes("not responding") ||
        message.includes("fetch failed") ||
        message.includes("ECONNRESET") ||
        message.includes("ETIMEDOUT");

      if (
        method === "GET" &&
        temporary &&
        attempt < attempts
      ) {
        console.log(`Retrying GET ${path}`);
        await sleep(700 * attempt);
        continue;
      }

      throw error;
    }
  }
}

function isAlreadyReplied(error) {
  return (error.message || "").toLowerCase()
    .includes("already has a reply");
}

// --------------------------------------------------
// TIME HELPERS
// --------------------------------------------------

function timeToMinutes(value) {
  if (!value || !/^\d{1,2}:\d{2}$/.test(String(value))) {
    return null;
  }

  const [h, m] = String(value).split(":").map(Number);
  return h * 60 + m;
}

function addMinutes(value, amount) {
  const current = timeToMinutes(value);

  if (current === null) return value;

  const total = (current + amount) % 1440;
  const h = Math.floor(total / 60);
  const m = total % 60;

  return `${String(h).padStart(2, "0")}:${String(m).padStart(2, "0")}`;
}

function isBefore(a, b) {
  const first = timeToMinutes(a);
  const second = timeToMinutes(b);

  return first !== null && second !== null && first < second;
}

function isAtOrAfter(a, b) {
  const first = timeToMinutes(a);
  const second = timeToMinutes(b);

  return first !== null && second !== null && first >= second;
}

// --------------------------------------------------
// ROOM AND BOOKING HELPERS
// --------------------------------------------------

function getRoomType(room) {
  if (room.type && ROOM_TYPES.includes(room.type)) {
    return room.type;
  }

  const digit = Number(String(room.room).slice(-1));

  if (digit === 1 || digit === 2) return "single";
  if (digit === 3 || digit === 4) return "double";

  return "family";
}

function getBookingRoom(booking) {
  return booking.room ? Number(booking.room) : null;
}

function getBookingId(event) {
  return event.data?.booking_id || event.booking_id;
}

async function getBookings() {
  const first = await api("/bookings");
  const bookings = [...(first.bookings || [])];

  for (let page = 2; page <= (first.pages || 1); page++) {
    const result = await api(`/bookings?page=${page}`);
    bookings.push(...(result.bookings || []));
  }

  return bookings;
}

async function getRooms() {
  const result = await api("/rooms");
  return result.rooms || [];
}

// Reconcile only when explicitly needed.
// Do not clear these maps during every allocation cycle.

function rememberExistingAssignments(bookings, rooms) {
  const roomMap = new Map(
    rooms.map(room => [Number(room.room), room])
  );

  for (const booking of bookings) {
    const bookingId = String(booking.booking_id);

    if (
      !booking.booking_id ||
      booking.status === "cancelled" ||
      booking.status === "checked_out"
    ) {
      releaseBooking(bookingId);
      continue;
    }

    const number = getBookingRoom(booking);

    if (!number) {
      releaseBooking(bookingId);
      continue;
    }

    const room = roomMap.get(number);

    if (!room) {
      releaseBooking(bookingId);
      continue;
    }

    if (
      room.occupied_by &&
      String(room.occupied_by) !== bookingId
    ) {
      releaseBooking(bookingId);
      continue;
    }

    // Expected guests must have a clean, usable room.
    if (
      booking.status === "expected" &&
      (
        room.clean !== true ||
        room.cleaner_inside ||
        isProtected(number)
      )
    ) {
      releaseBooking(bookingId);
      continue;
    }

    const existing = reservedRooms.get(number);

    if (
      !room.occupied_by &&
      existing &&
      String(existing) !== bookingId
    ) {
      releaseBooking(bookingId);
      continue;
    }

    assignedBookings.set(bookingId, number);

    if (!room.occupied_by) {
      reservedRooms.set(number, bookingId);
    }
  }
}


function releaseBooking(bookingId) {
  const oldRoom = assignedBookings.get(bookingId);

  if (
    oldRoom !== undefined &&
    reservedRooms.get(oldRoom) === bookingId
  ) {
    reservedRooms.delete(oldRoom);
  }

  assignedBookings.delete(bookingId);
}

// --------------------------------------------------
// ROOM SUITABILITY
// --------------------------------------------------

function getRequirements(booking) {
  const comment = (booking.comment || "").toLowerCase();

  let requiredType = ROOM_TYPES.indexOf(booking.room_type);

  if (requiredType < 0) requiredType = 0;

  if (/bigger room|larger room|upgrade|bigger bed|larger bed/.test(comment)) {
    requiredType = Math.max(requiredType, 1);
  }

  if (/family room/.test(comment)) {
    requiredType = Math.max(requiredType, 2);
  }

  let minFloor = 1;
  let maxFloor = 4;

  if (
    booking.step_free === true ||
    /wheelchair|step.free|accessible room|accessibility/.test(comment)
  ) {
    maxFloor = 1;
  }

  if (
    /nothing above the second|no higher than the second|second floor or below|floor 2 or below/.test(comment)
  ) {
    maxFloor = Math.min(maxFloor, 2);
  }

  if (
    /floor 3 or higher|floor three or higher|third floor or higher|floor 3 or above|higher floor|street noise/.test(comment)
  ) {
    minFloor = Math.max(minFloor, 3);
  }

  if (/ground floor|first floor|floor 1\b/.test(comment)) {
    maxFloor = Math.min(maxFloor, 1);
  }

  return { requiredType, minFloor, maxFloor };
}

function isProtected(roomNumber) {
  const number = Number(roomNumber);
  const until = protectedRooms.get(number);

  if (!until) return false;

  if (isAtOrAfter(hotelTime, until)) {
    protectedRooms.delete(number);
    return false;
  }

  return true;
}

function chooseRoom(booking, rooms, excluded = new Set()) {
  const requirements = getRequirements(booking);

  if (requirements.minFloor > requirements.maxFloor) {
    return null;
  }

  const candidates = rooms.filter(room => {
    const number = Number(room.room);
    const typeIndex = ROOM_TYPES.indexOf(getRoomType(room));

    if (room.occupied_by) return false;
    if (room.clean !== true) return false;
    if (room.cleaner_inside) return false;

    if (excluded.has(number) || excluded.has(String(number))) {
      return false;
    }

    const reservedFor = reservedRooms.get(number);

    if (
      reservedFor &&
      String(reservedFor) !== String(booking.booking_id)
    ) {
      return false;
    }

    if (isProtected(number)) return false;

    if (
      Number(room.floor) < requirements.minFloor ||
      Number(room.floor) > requirements.maxFloor
    ) {
      return false;
    }

    if (typeIndex < requirements.requiredType) return false;

    return true;
  });

  candidates.sort((a, b) => {
    const typeDifference =
      ROOM_TYPES.indexOf(getRoomType(a)) -
      ROOM_TYPES.indexOf(getRoomType(b));

    if (typeDifference !== 0) return typeDifference;

    return Number(a.floor) - Number(b.floor);
  });

  return candidates[0] || null;
}

// --------------------------------------------------
// ASSIGNMENT
// --------------------------------------------------

async function assignBooking(booking, room) {
  const number = Number(room.room);
  const bookingId = String(booking.booking_id);

  const reservedFor = reservedRooms.get(number);

  if (reservedFor && String(reservedFor) !== bookingId) {
    return false;
  }

  const rooms = await getRooms();

  const current = rooms.find(
    item => Number(item.room) === number
  );

  if (
    !current ||
    current.occupied_by ||
    current.clean !== true ||
    current.cleaner_inside ||
    isProtected(number)
  ) {
    console.log("Room no longer suitable:", number);
    return false;
  }

  try {
    const result = await api("/assign", "POST", {
      booking_id: bookingId,
      room: number
    });

    const previous = assignedBookings.get(bookingId);

    if (
      previous !== undefined &&
      previous !== number &&
      reservedRooms.get(previous) === bookingId
    ) {
      reservedRooms.delete(previous);
    }

    reservedRooms.set(number, bookingId);
    assignedBookings.set(bookingId, number);

    console.log(`ASSIGNED: ${booking.guest} -> ${number}`, result);

    return true;

  } catch (error) {
    console.error(
      `Assignment failed for ${booking.guest}:`,
      error.message
    );

    return false;
  }
}


async function allocateRooms() {
  const bookings = await getBookings();
  const rooms = await getRooms();

  rememberExistingAssignments(bookings, rooms);

  const waiting = bookings
    .filter(booking =>
      booking.status === "expected" &&
      !assignedBookings.has(String(booking.booking_id))
    )
    .sort((a, b) => {
      const aTime = timeToMinutes(a.arrival_time) ?? 9999;
      const bTime = timeToMinutes(b.arrival_time) ?? 9999;

      return aTime - bTime;
    });

  for (const booking of waiting) {
    const currentRooms = await getRooms();

    const candidate = chooseRoom(booking, currentRooms);

    if (!candidate) {
      console.log("Waiting for suitable room:", booking.guest);
      continue;
    }

    await assignBooking(booking, candidate);
  }
}


// --------------------------------------------------
// CLEANING
// --------------------------------------------------

async function cleanRooms(priorityRooms = []) {
  const rooms = await getRooms();

  for (const room of rooms) {
    const number = Number(room.room);

    if (room.clean === true) {
      cleaningStarted.delete(number);
    } else if (room.cleaner_inside) {
      cleaningStarted.add(number);
    } else {
      cleaningStarted.delete(number);
    }
  }

  const active = rooms.filter(room => room.cleaner_inside).length;
  let available = Math.max(0, MAX_CLEANERS - active);

  if (available === 0) return;

  const priority = new Set(priorityRooms.map(Number));

  const dirty = rooms
    .filter(room =>
      room.clean === false &&
      !room.occupied_by &&
      !room.cleaner_inside &&
      !cleaningStarted.has(Number(room.room))
    )
    .sort((a, b) => {
      const ap = priority.has(Number(a.room)) ? 0 : 1;
      const bp = priority.has(Number(b.room)) ? 0 : 1;
      return ap - bp;
    });

  for (const room of dirty) {
    if (available <= 0) break;

    const number = Number(room.room);

    // A dirty room cannot remain reserved for an arriving guest.
    const reservation = reservedRooms.get(number);

    if (reservation) {
      reservedRooms.delete(number);

      if (assignedBookings.get(reservation) === number) {
        assignedBookings.delete(reservation);
      }
    }

    try {
      const result = await api("/clean", "POST", {
        room: number
      });

      cleaningStarted.add(number);
      available--;

      console.log(`CLEANING: ${number}`, result);

    } catch (error) {
      console.error(`Cleaning failed: ${number}`, error.message);
    }
  }
}

// --------------------------------------------------
// REPAIRS
// --------------------------------------------------

function queueRepair(room) {
  const number = Number(room);

  if (
    !number ||
    repairsStarted.has(number) ||
    repairQueue.includes(number)
  ) {
    return;
  }

  repairQueue.push(number);
}

async function startRepairs() {
  if (repairBusyUntil && isBefore(hotelTime, repairBusyUntil)) {
    return;
  }

  if (Date.now() < repairRetryAt) return;

  repairBusyUntil = null;

  if (!repairQueue.length) return;

  const room = repairQueue[0];

  try {
    const result = await api("/repair", "POST", { room });

    repairQueue.shift();
    repairsStarted.add(room);

    repairBusyUntil =
      result.ready_at || addMinutes(hotelTime, 45);

    console.log(`REPAIR STARTED: ${room}`, result);

  } catch (error) {
    console.error(`Repair failed for ${room}:`, error.message);

    // Back off rather than repeatedly submitting the same POST.
    repairRetryAt = Date.now() + 5000;
  }
}

// --------------------------------------------------
// GUEST MESSAGES
// --------------------------------------------------

function classifyMessage(text) {
  const value = text.toLowerCase();
  const topics = [];

  const safety =
    /hurt|injur|unsafe|danger|fire|emergency|allerg|burning smell|smoke|electric shock|power socket|gas smell/.test(value);

  const refund =
    /refund|money back|reimburse|compensation/.test(value);

  if (safety) topics.push("safety");
  if (refund) topics.push("refund");

  if (/broken|not working|doesn't work|does not work|faulty|leaking|damaged/.test(value)) {
    topics.push("room_problem");
  }

  if (/noise|noisy|loud|neighbour|neighbor/.test(value)) {
    topics.push("noise");
  }

  if (/late arrival|arriving late|late check.in|delayed flight/.test(value)) {
    topics.push("late_arrival");
  }

  if (/early check.in|arrive early|check in early/.test(value)) {
    topics.push("early_checkin");
  }

  if (/lost|left behind|missing item|forgotten/.test(value)) {
    topics.push("lost_property");
  }

  if (!topics.length) topics.push("question");

  return {
    topics: [...new Set(topics)],
    escalate: safety || refund,
    safety,
    refund,
    broken: topics.includes("room_problem")
  };
}

function makeReply(result) {
  if (result.safety) {
    return "Thank you for informing us. We are treating this as urgent and escalating it to the manager immediately. Please keep a safe distance from the affected area.";
  }

  if (result.refund) {
    return "Thank you for contacting us. I have escalated your refund request to the manager, who is the only person authorised to approve it.";
  }

  if (result.broken) {
    return "Thank you for letting us know. We have logged the issue and are arranging for our maintenance team to attend to it.";
  }

  if (result.topics.includes("late_arrival")) {
    return "Thank you for letting us know. We have recorded your late arrival information.";
  }

  if (result.topics.includes("early_checkin")) {
    return "Thank you for your message. We have recorded your early check-in request, subject to room availability.";
  }

  if (result.topics.includes("noise")) {
    return "We are sorry about the disturbance. We have recorded your concern and will look into it.";
  }

  if (result.topics.includes("lost_property")) {
    return "Thank you for contacting us. We have recorded your lost-property enquiry and will check with the team.";
  }

  return "Thank you for your message. We have received your enquiry and will check the details with our team.";
}

async function handleMessage(event) {
  const data = event.data || {};
  const messageId = data.message_id;
  const bookingId = data.booking_id;
  const message = data.text || "";

  if (!messageId) {
    console.log("Message event missing message_id");
    return;
  }

  if (repliedMessages.has(messageId)) return;

  const classification = classifyMessage(message);

  if (classification.broken && bookingId) {
    try {
      const rooms = await getRooms();

      let room = rooms.find(
        item => String(item.occupied_by) === String(bookingId)
      );

      if (!room) {
        const bookings = await getBookings();
        const booking = bookings.find(
          item => String(item.booking_id) === String(bookingId)
        );

        if (booking?.room) {
          room = rooms.find(
            item => Number(item.room) === Number(booking.room)
          );
        }
      }

      if (room) queueRepair(room.room);

    } catch (error) {
      console.error("Repair identification failed:", error.message);
    }
  }

  try {
    const result = await api("/reply", "POST", {
      message_id: messageId,
      text: makeReply(classification),
      topics: classification.topics,
      escalate: classification.escalate
    });

    repliedMessages.add(messageId);
    console.log(`MESSAGE REPLIED: ${messageId}`, result);

  } catch (error) {
    if (isAlreadyReplied(error)) {
      repliedMessages.add(messageId);
      console.log(`MESSAGE ALREADY REPLIED: ${messageId}`);
      return;
    }

    throw error;
  }
}

// --------------------------------------------------
// NOTICE PARSING
// --------------------------------------------------

function parseDuration(text) {
  const value = text.toLowerCase();

  const words = {
    one: 1,
    two: 2,
    three: 3,
    four: 4,
    five: 5,
    half: 0.5
  };

  const match = value.match(
    /(?:stay that way|remain|keep them|keep the rooms)[\s\S]{0,60}?(?:for\s+)?(one|two|three|four|five|half|\d+(?:\.\d+)?)\s*(hours?|hrs?|minutes?|mins?)/i
  );

  if (!match) return 60;

  const amount = words[match[1].toLowerCase()] ?? Number(match[1]);
  const unit = match[2].toLowerCase();

  return unit.startsWith("hour") || unit.startsWith("hr")
    ? amount * 60
    : amount;
}

function parseNotice(text) {
  const deadlineMatch = text.match(
    /\b(?:at|by|before|no later than)\s+(\d{1,2}:\d{2})\b/i
  );

  const rooms = [
    ...new Set(
      [...text.matchAll(/\b(?:room\s*)?(\d{3})\b/gi)]
        .map(match => Number(match[1]))
        .filter(number => number >= 101 && number <= 405)
    )
  ];

  if (!deadlineMatch || !rooms.length) return null;

  const deadline = deadlineMatch[1].padStart(5, "0");
  const duration = parseDuration(text);

  return {
    rooms,
    deadline,
    duration,
    until: addMinutes(deadline, duration)
  };
}

async function handleNotice(event) {
  const text =
    event.data?.text ||
    event.text ||
    (typeof event.data === "string" ? event.data : "");

  console.log("IMPORTANT NOTICE:", text);

  const parsed = parseNotice(text);

  if (!parsed) {
    console.error("NOTICE COULD NOT BE PARSED:", text);
    return;
  }

  for (const number of parsed.rooms) {
    const existing = noticeTasks.find(
      task => task.room === number
    );

    if (existing) {
      existing.deadline = parsed.deadline;
      existing.until = parsed.until;
    } else {
      noticeTasks.push({
        room: number,
        deadline: parsed.deadline,
        until: parsed.until
      });
    }

    protectedRooms.set(number, parsed.until);
  }

  console.log("NOTICE REQUIREMENTS:", parsed);

  await enforceNoticeTasks();
}

// --------------------------------------------------
// NOTICE ENFORCEMENT
// --------------------------------------------------

async function enforceNoticeTasks() {
  if (!noticeTasks.length) return;

  const rooms = await getRooms();
  const bookings = await getBookings();

  for (const task of noticeTasks) {
    const target = rooms.find(
      room => Number(room.room) === task.room
    );

    if (!target) continue;

    if (target.occupied_by) {
      const booking = bookings.find(
        item =>
          String(item.booking_id) === String(target.occupied_by)
      );

      if (!booking) {
        console.log("Notice occupant not found:", task.room);
        continue;
      }

      const moveKey = `${booking.booking_id}-${task.room}`;

      const alternative = chooseRoom(
        booking,
        rooms,
        new Set([task.room])
      );

      if (!alternative) {
        console.log(
          `NOTICE: no suitable alternative for ${booking.guest}`
        );
        continue;
      }

      const moved = await assignBooking(booking, alternative);

      if (moved) {
        noticeMoves.add(moveKey);

        // Release the old room so it can be cleaned.
        if (reservedRooms.get(task.room) === booking.booking_id) {
          reservedRooms.delete(task.room);
        }

        cleaningStarted.delete(task.room);

        console.log(
          `NOTICE MOVE: ${booking.guest} from ${task.room} to ${alternative.room}`
        );
      }

      continue;
    }

    if (target.clean === false && !target.cleaner_inside) {
      console.log(
        `NOTICE: room ${task.room} needs cleaning by ${task.deadline}`
      );
    }
  }

  await cleanRooms(noticeTasks.map(task => task.room));
}

// --------------------------------------------------
// EVENTS
// --------------------------------------------------

async function processEvents() {
  const result = await api(`/events?after=${encodeURIComponent(cursor)}`);
  const events = result.events || [];

  if (!events.length) {
    if (result.next !== undefined && result.next !== null) {
      cursor = result.next;
    }
    return;
  }

  let allProcessed = true;

  for (const event of events) {
    try {
      const data = event.data || {};
      const bookingId = data.booking_id || event.booking_id;
      const room = Number(data.room || event.room);

      switch (event.type) {
        case "message.received":
          await handleMessage(event);
          break;

        case "notice":
          await handleNotice(event);
          break;

        case "booking.cancelled":
          if (bookingId) releaseBooking(bookingId);
          break;

        case "guest.checked_out":
          if (bookingId) releaseBooking(bookingId);

          if (room) {
            const reservation = reservedRooms.get(room);

            if (reservation) {
              reservedRooms.delete(room);
              if (assignedBookings.get(reservation) === room) {
                assignedBookings.delete(reservation);
              }
            }

            cleaningStarted.delete(room);
          }
          break;

        case "cleaning.finished":
          if (room) cleaningStarted.delete(room);
          break;

        case "repair.finished":
          if (room) {
            repairsStarted.delete(room);

            const index = repairQueue.indexOf(room);
            if (index !== -1) repairQueue.splice(index, 1);
          }

          repairBusyUntil = null;
          break;

        case "guest.arrived":
        case "booking.created":
        case "booking.changed":
          // Main loop performs allocation after event processing.
          break;
      }

      if (event.seq !== undefined && event.seq !== null) {
        cursor = event.seq;
      }

    } catch (error) {
      allProcessed = false;

      console.error(
        "EVENT PROCESSING FAILED:",
        event.event_id || event.seq,
        error.message
      );

      // Do not advance beyond a failed event.
      break;
    }
  }

  // The official next cursor is safe only when the entire batch
  // was processed successfully.
  if (
    allProcessed &&
    result.next !== undefined &&
    result.next !== null
  ) {
    cursor = result.next;
  } else if (
    allProcessed &&
    events.every(event => event.seq !== undefined)
  ) {
    cursor = events[events.length - 1].seq;
  }
}

// --------------------------------------------------
// MAIN LOOP
// --------------------------------------------------

async function main() {
  console.log("HOTEL AUTOMATION STARTED");

  const status = await api("/status");
  hotelTime = status.hotel_time || hotelTime;

  if (status.finished) {
    console.log("Hotel day already finished.");
    return;
  }

  // Initial reconciliation with actual room state.
  const initialBookings = await getBookings();
  const initialRooms = await getRooms();

  rememberExistingAssignments(initialBookings, initialRooms);

  while (running) {
    try {
      const status = await api("/status");
      hotelTime = status.hotel_time || hotelTime;

      if (status.finished) {
        running = false;
        break;
      }

      await processEvents();

      const now = Date.now();

      // Recheck notices frequently.
      if (noticeTasks.length && now - lastNoticeCheckAt >= 4000) {
        lastNoticeCheckAt = now;
        await enforceNoticeTasks();
      }

      // Avoid repeatedly fetching bookings and rooms every second.
      if (now - lastAllocationAt >= 8000) {
        lastAllocationAt = now;
        await allocateRooms();
      }

      if (now - lastCleaningAt >= 8000) {
        lastCleaningAt = now;
        await cleanRooms(noticeTasks.map(task => task.room));
      }

      await startRepairs();

    } catch (error) {
      const message = error.message || "";

      if (
        message.includes("hotel day is over") ||
        message.includes("day is over")
      ) {
        running = false;
        break;
      }

      console.error("Temporary error:", message);
    }

    await sleep(1000);
  }

  console.log("HOTEL DAY FINISHED");
}

main().catch(error => {
  console.error("FATAL ERROR:", error.message);
});

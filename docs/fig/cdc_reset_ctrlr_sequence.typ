#import "@local/rtlfig:0.1.0": *

// One direction of the reset controller: the hardware on top, one clear sequence over time below
#let (xw, xa, xb, xe) = (14, 118, 168, 262)   // outer edges and clock boundaries
#let (ci, cr) = (96, 190)                     // initiator and receiver columns
#let half = 14                                // half width of a phase bar
#let (y-phase, y-ack) = (180, 168)
#let (y-top, y-end) = (120, -9)               // extent of the time axis

// Start of each phase at the initiator. A phase takes `cross` to arrive and `settle` to be stable.
#let (cross, settle) = (7, 8)
#let (t-isolate, t-clear, t-post, t-idle) = (109, 78, 50, 22)
#let phases = (
  (t-isolate, t-clear, "ISOLATE", "2'b00", "ack = 3'b001, once isolate_ack_i"),
  (t-clear, t-post, "CLEAR", "2'b01", "ack = 3'b010, once clear_ack_i"),
  (t-post, t-idle, "POST_CLEAR", "2'b11", "ack = 3'b100"),
  (t-idle, y-end, "IDLE", "2'b10", none),
)

#let bar(x, half, y0, y1, title: none, sub: none, fill: paper) = {
  draw.rect((x - half, y1), (x + half, y0), fill: fill, stroke: pen("detail"))
  let y = (y0 + y1) / 2
  if title != none { note((x, y + if sub != none { 1.5 } else { 0 }), title, weight: "bold") }
  if sub != none { note((x, y - 1.5), sub) }
}
#let message(x0, y0, x1, y1, body) = {
  draw.line((x0, y0), (x1, y1), stroke: pen("vec"), mark: (end: ">", fill: ink(none), scale: 0.6))
  note(((x0 + x1) / 2, (y0 + y1) / 2 + calc.max(1, body.len() / 16)), body, anchor: "south")
}
#let event(y, x0, x1, side, ..lines) = {
  draw.line((x0, y), (x1, y), stroke: pen("detail", color: "sys", dash: "dotted"))
  let n = lines.pos().len()
  for (i, body) in lines.pos().enumerate() {
    note((if side == "east" { x0 } else { x1 }, y + 1.5 * (n - 1) - 3 * i), body, anchor: side)
  }
}

#schematic({
  section("hardware", {
    note((xw, 209), "Hardware", anchor: "west", pad: 0, size: heading-size, weight: "bold")
    note((xw, 204), "Exists once per direction. All parts run in parallel.", anchor: "west", pad: 0)
    region((xw, 154), (xa, 199), "initiator clock", dom: "tx", clk: 161)
    region((xb, 154), (xe, 199), "receiver clock", dom: "rx", clk: 161)
    span(xa, xb, 203, "asynchronous")
    put("init", fsm(30, 24, title: "initiator", sub: "phase_q", dom: "tx", ports: (
      ("phase", "east", 6), ("ack", "east", 18), ("clear", "west", 6), ("rst", "west", 18))), at: (78, 174))
    put("recv", block(30, 24, title: "receiver", sub: "acknowledges", ports: (
      ("phase", "west", 6), ("ack", "west", 18))), at: (236, 174))
    put("s-phase", sync(dom: "rx"), at: (xb + 3, y-phase), anchor: "d")
    put("stab", block(18, 11, title: "stable", sub: "≥ 3 samples", ports: (
      ("in", "west", 5.5), ("out", "east", 5.5))), at: (197, y-phase))
    put("ackq", reg(small: true, dom: "rx"), at: (197, y-ack), anchor: "d", dir: "west", name: "ack_q")
    put("s-ack", sync(dom: "tx"), at: (xa - 3, y-ack), anchor: "d", dir: "west")
    wire("init.phase", "s-phase.d", kind: "vec")
    wire("s-phase.q", "stab.in", kind: "vec")
    wire("stab.out", "recv.phase", kind: "vec", arrow: true)
    wire("recv.ack", "ackq.d", kind: "vec")
    wire("ackq.q", "s-ack.d", kind: "vec")
    wire("s-ack.q", "init.ack", kind: "vec", arrow: true)
    note((143, y-phase), "phase", anchor: "south")
    note((143, y-phase), "2 bit, Gray", anchor: "north")
    note((143, y-ack), "ack", anchor: "south")
    note((143, y-ack), "3 bit, one-hot", anchor: "north")
    wire((xw, y-phase), "init.clear")
    flag((xw, y-phase), "clear_i")
    wire((xw, y-ack), "init.rst")
    flag((xw, y-ack), "rst_ni")
  })

  draw.line((0, 147), (xe + 14, 147), stroke: pen("detail", color: "sys"))

  section("sequence", {
    note((xw, 141), "Sequence", anchor: "west", pad: 0, size: heading-size, weight: "bold")
    note((xw, 136), "One clear on this hardware. Time runs down, not to scale.", anchor: "west", pad: 0)
    draw.line((6, y-top), (6, y-end), stroke: pen("vec"), mark: (end: ">", fill: ink(none), scale: 0.6))
    note((6, y-top), "time", anchor: "south", weight: "bold")

    for (x, title, sub, dom) in (
      (ci, "initiator", "phase_q", "tx"), (cr, "receiver", "synchronized phase", "rx"),
    ) {
      note((x, 127), title, size: heading-size, weight: "bold", color: dom)
      note((x, 123), sub, color: dom)
    }
    for (x, title) in ((60, "clear_o"), (73, "isolate_o"), (213, "isolate_o"), (226, "clear_o")) {
      note((x, 123), title)
      draw.line((x, y-top), (x, y-end), stroke: pen("detail", color: "sys"))
    }

    event(t-isolate, 54, ci - half, "east", "clear_i, or rst_ni low")
    event(t-clear, 54, ci - half, "east", "isolate_ack_i &&", "ack == 3'b001, twice in a row")
    event(t-post, 54, ci - half, "east", "clear_ack_i &&", "ack == 3'b010")
    event(t-idle, 54, ci - half, "east", "ack == 3'b100")
    event(t-isolate - cross, cr + half, 232, "west", "first sample isolates")
    event(t-clear - cross, cr + half, 232, "west", "first sample clears")
    event(t-post - cross, cr + half, 232, "west", "clear ends")
    event(t-idle - cross - settle, cr + half, 232, "west", "stable IDLE releases")

    bar(73, 2, t-isolate, t-idle, fill: accent("tx"))
    bar(60, 2, t-clear, t-post, fill: accent("tx"))
    bar(213, 2, t-isolate - cross, t-idle - cross - settle, fill: accent("rx"))
    bar(226, 2, t-clear - cross, t-post - cross, fill: accent("rx"))

    bar(ci, half, y-top, t-isolate, title: "IDLE")
    bar(cr, half, y-top, t-isolate - cross, title: "IDLE", sub: "stable")
    for (t, next, name, code, ack) in phases {
      let active = name != "IDLE"
      let seen = t - cross
      bar(ci, half, t, next, title: name, fill: if active { tint("tx") } else { paper })
      bar(cr, half, seen, seen - settle, title: "settling", fill: tint("sys"))
      bar(cr, half, seen - settle, calc.max(next - cross, y-end), title: name, sub: "stable",
        fill: if active { tint("rx") } else { paper })
      message(ci + half, t, cr - half, seen, "phase = " + code)
      if ack != none { message(cr - half, seen - settle - 1, ci + half, seen - settle - 1 - cross, ack) }
    }
  })

  note((xw, -16), "rst_ni starts the sequence only with ClearOnAsyncReset = 1. Otherwise it resets phase_q to IDLE.", anchor: "west", pad: 0)
  note((xw, -21), "ack is 3'b000 while the phase is settling or IDLE.", anchor: "west", pad: 0)
  note((xw, -26), "The other direction has its own copy of this hardware and can run its own sequence at the same time.", anchor: "west", pad: 0)
})

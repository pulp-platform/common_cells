#import "@local/rtlfig:0.1.0": *

// Clock domains and asynchronous signals of cc_cdc_2phase_clearable: the payload handshake
// on top, the two symmetric halves of the reset controller below
#let (xw, xa, xb, xe) = (6, 128, 176, 298)   // outer edges and clock boundaries
#let (ca, cb) = (66, 238)                    // block columns
#let (y-data, y-req, y-ack) = (176, 166, 152)
#let (y-ab-phase, y-ba-ack, y-ab-ack, y-ba-phase) = (114, 96, 50, 32)

#let half-ports(side, outer, inner) = (
  phase: (("phase", side, 7), ("ack", side, 25), ("rst", outer, 7), ("clear", outer, 16), ("own", inner, 17)),
  ack: (("ack", side, 25), ("phase", side, 7)),
)

#schematic({
  section("regions", {
    region((xw, 8), (xa, 196), "source clock", dom: "tx", sub: "src_clk_i", clk: 140)
    region((xb, 8), (xe, 196), "destination clock", dom: "rx", sub: "dst_clk_i", clk: 140)
    region((44, 14), (xa - 1, 134), "cc_cdc_reset_ctrlr_half", dom: none)
    region((xb + 1, 14), (260, 134), "cc_cdc_reset_ctrlr_half", dom: none)
  })
  section("spans", {
    span(xa, xb, 206, "asynchronous")
    note(((xa + xb) / 2, 201), "each path ≤ the shorter clock period")
    note(((xa + xb) / 2, 12), "N = SyncStages, N − 1 at least 2")
  })

  section("payload", {
    put("src", block(34, 38, title: "2-phase source", sub: "isolate gates valid, ready", ports: (
      ("data", "east", 8), ("req", "east", 18), ("ack", "east", 32),
      ("in", "west", 13), ("ready", "west", 25), ("ctl", "south", 8))), at: (ca, 165))
    put("dst", block(34, 38, title: "2-phase destination", sub: "isolate gates valid, ready", ports: (
      ("data", "west", 8), ("req", "west", 18), ("ack", "west", 32),
      ("out", "east", 13), ("ready", "east", 25), ("ctl", "south", 26))), at: (cb, 165))
    put("s-req", sync(dom: "rx"), at: (xb + 3, y-req), anchor: "d", name: "N")
    put("s-ack", sync(dom: "tx"), at: (xa - 3, y-ack), anchor: "d", dir: "west", name: "N")
    wire("src.data", "dst.data", kind: "bus")
    wire("src.req", "s-req.d")
    wire("s-req.q", "dst.req")
    wire("dst.ack", "s-ack.d")
    wire("s-ack.q", "src.ack", arrow: true)
    note((152, y-data), "async_payload_data", anchor: "south")
    note((152, y-req), "async_payload_req", anchor: "south")
    note((152, y-ack), "async_payload_ack", anchor: "south")
    wire((xw, 171), "src.in", kind: "bus")
    flag((xw, 171), "src_data_i, src_valid_i")
    wire((xw, 159), "src.ready")
    flag((xw, 159), "src_ready_o", kind: "out")
    wire("dst.out", (xe, 171), kind: "bus")
    flag((xe, 171), "dst_data_o, dst_valid_o", kind: "out", side: "east")
    wire("dst.ready", (xe, 159))
    flag((xe, 159), "dst_ready_i", side: "east")
  })

  section("source half", {
    put("a-init", fsm(34, 32, title: "initiator", sub: ("phase_q",), dom: "tx",
      ports: half-ports("east", "west", "south").phase), at: (ca, 105))
    put("a-dec", block(34, 14, title: "isolate, clear", sub: "own or remote phase", ports: (
      ("own", "north", 17), ("remote", "east", 4), ("stable", "east", 10), ("ctl", "west", 4), ("pend", "west", 10))), at: (ca, 73))
    put("a-recv", block(34, 32, title: "receiver", sub: "acknowledges the phase", ports: (
      ("ack", "east", 7), ("phase", "east", 25))), at: (ca, 41))
    put("a-s-ack", sync(dom: "tx"), at: (xa - 3, y-ba-ack), anchor: "d", dir: "west", name: "N − 1")
    put("a-s-ph", sync(dom: "tx"), at: (xa - 3, y-ba-phase), anchor: "d", dir: "west", name: "N − 1")
    put("a-stab", block(16, 11, title: "stable", sub: "≥ 3 samples", ports: (("in", "east", 5.5), ("out", "west", 5.5))), at: (103, y-ba-phase))
    put("a-ackq", reg(small: true, dom: "tx"), at: (103, y-ab-ack), anchor: "d", name: "ack_q")
    wire("a-init.own", "a-dec.own", kind: "vec")
    wire("a-s-ack.q", "a-init.ack", kind: "vec", arrow: true)
    wire("a-s-ph.q", "a-stab.in", kind: "vec")
    wire("a-stab.out", "a-recv.phase", kind: "vec", arrow: true)
    // A non-IDLE sample isolates immediately. Release requires local IDLE and stable remote IDLE.
    dot((114, y-ba-phase))
    wire((114, y-ba-phase), (114, 76), "a-dec.remote", kind: "vec", arrow: true)
    note((99, 76), "assert", anchor: "south")
    dot((89, y-ba-phase))
    wire((89, y-ba-phase), (89, 70), "a-dec.stable", kind: "vec", arrow: true)
    note((89, 66), "release", anchor: "west")
    wire("a-recv.ack", "a-ackq.d", kind: "vec")
    wire("a-dec.ctl", (36, 76), (36, 138), (57, 138), "src.ctl", kind: "vec", both: true)
    note((57, 138), "isolate, clear and their acknowledgments", anchor: "west")
    wire("a-dec.pend", (xw, 70))
    flag((xw, 70), "src_clear_pending_o", kind: "out")
    wire((xw, y-ab-phase), "a-init.rst")
    flag((xw, y-ab-phase), "src_rst_ni")
    note((24, y-ab-phase), "async assert", anchor: "south")
    wire((xw, 105), "a-init.clear")
    flag((xw, 105), "src_clear_i")
  })

  section("destination half", {
    put("b-recv", block(34, 32, title: "receiver", sub: "acknowledges the phase", ports: (
      ("phase", "west", 7), ("ack", "west", 25))), at: (cb, 105))
    put("b-dec", block(34, 14, title: "isolate, clear", sub: "own or remote phase", ports: (
      ("own", "south", 17), ("remote", "west", 4), ("stable", "west", 10), ("ctl", "east", 4), ("pend", "east", 10))), at: (cb, 73))
    put("b-init", fsm(34, 32, title: "initiator", sub: ("phase_q",), dom: "rx",
      ports: half-ports("west", "east", "north").ack + (("rst", "east", 7), ("clear", "east", 16), ("own", "north", 17))), at: (cb, 41))
    put("b-s-ph", sync(dom: "rx"), at: (xb + 3, y-ab-phase), anchor: "d", name: "N − 1")
    put("b-s-ack", sync(dom: "rx"), at: (xb + 3, y-ab-ack), anchor: "d", name: "N − 1")
    put("b-stab", block(16, 11, title: "stable", sub: "≥ 3 samples", ports: (("in", "west", 5.5), ("out", "east", 5.5))), at: (201, y-ab-phase))
    put("b-ackq", reg(small: true, dom: "rx"), at: (201, y-ba-ack), anchor: "d", dir: "west", name: "ack_q")
    wire("b-init.own", "b-dec.own", kind: "vec")
    wire("b-s-ph.q", "b-stab.in", kind: "vec")
    wire("b-stab.out", "b-recv.phase", kind: "vec")
    dot((190, y-ab-phase))
    wire((190, y-ab-phase), (190, 76), "b-dec.remote", kind: "vec", arrow: true)
    note((203, 76), "assert", anchor: "south")
    dot((215, y-ab-phase))
    wire((215, y-ab-phase), (215, 70), "b-dec.stable", kind: "vec", arrow: true)
    note((215, 66), "release", anchor: "east")
    wire("b-recv.ack", "b-ackq.d", kind: "vec")
    wire("b-s-ack.q", (221, y-ab-ack), kind: "vec")
    wire("b-dec.ctl", (268, 76), (268, 138), (247, 138), "dst.ctl", kind: "vec", both: true)
    note((247, 138), "isolate, clear and their acknowledgments", anchor: "east")
    wire("b-dec.pend", (xe, 70))
    flag((xe, 70), "dst_clear_pending_o", kind: "out", side: "east")
    wire((xe, y-ab-ack), "b-init.rst")
    flag((xe, y-ab-ack), "dst_rst_ni", side: "east")
    note((280, y-ab-ack), "async assert", anchor: "south")
    wire((xe, 41), "b-init.clear")
    flag((xe, 41), "dst_clear_i", side: "east")
  })

  section("controller crossings", {
    wire("a-init.phase", "b-s-ph.d", kind: "vec")
    wire("b-ackq.q", "a-s-ack.d", kind: "vec")
    wire("a-ackq.q", "b-s-ack.d", kind: "vec")
    wire((221, y-ba-phase), "a-s-ph.d", kind: "vec")
    for (y, name, code) in (
      (y-ab-phase, "async_reset_src2dst_next_phase", "2 bit, Gray"),
      (y-ba-ack, "async_reset_dst2src_ack", "3 bit, one-hot"),
      (y-ab-ack, "async_reset_src2dst_ack", "3 bit, one-hot"),
      (y-ba-phase, "async_reset_dst2src_next_phase", "2 bit, Gray"),
    ) {
      note((152, y), name, anchor: "south")
      note((152, y), code, anchor: "north")
    }
  })
})

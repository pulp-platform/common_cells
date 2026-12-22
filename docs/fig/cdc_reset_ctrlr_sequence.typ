#import "@local/rtlfig:0.1.0": *

// One clear sequence of cc_cdc_reset_ctrlr: the initiator FSM in its clock and the answer of
// the receiver in the other clock, time runs downwards
#let (xw, xa, xb, xe) = (4, 122, 172, 254)
#let (ci, cr) = (60, 220)
#let rows = (
  ("idle", 160, "IDLE", "2'b10", "stable IDLE", "releases isolate_o", "3'b000"),
  ("isolate", 120, "ISOLATE", "2'b00", "stable ISOLATE", "waits for isolate_ack_i", "3'b001"),
  ("clear", 80, "CLEAR", "2'b01", "stable CLEAR", "clear_o, waits for clear_ack_i", "3'b010"),
  ("post", 40, "POST_CLEAR", "2'b11", "stable POST_CLEAR", "stays isolated", "3'b100"),
)
#let outputs = (idle: "no own request", isolate: "isolate_o", clear: "isolate_o, clear_o", post: "isolate_o")

#schematic({
  section("regions", {
    region((xw, 20), (xa, 190), "initiator clock", dom: "tx", sub: "phase_q", clk: 100)
    region((xb, 20), (xe, 190), "receiver clock", dom: "rx", sub: "ack_q", clk: 100)
    span(xa, xb, 195, "asynchronous")
  })

  section("phases", {
    for (id, y, state, code, seen, action, ack) in rows {
      put(id, fsm(42, 20, title: state, sub: (outputs.at(id),), dom: "tx", ports: (
        ("phase", "east", 5), ("ack", "east", 15), ("in", "north", 21), ("out", "south", 21),
        ("loop", "west", 5), ("rst", "west", 15))), at: (ci, y))
      put("r-" + id, block(46, 20, title: seen, sub: action, ports: (
        ("phase", "west", 5), ("ack", "west", 15))), at: (cr, y))
      put("sp-" + id, sync(dom: "rx"), at: (xb + 3, y + 5), anchor: "d")
      put("sa-" + id, sync(dom: "tx"), at: (xa - 3, y - 5), anchor: "d", dir: "west")
      wire(id + ".phase", "sp-" + id + ".d", kind: "vec")
      wire("sp-" + id + ".q", "r-" + id + ".phase", kind: "vec", arrow: true)
      wire("r-" + id + ".ack", "sa-" + id + ".d", kind: "vec")
      wire("sa-" + id + ".q", id + ".ack", kind: "vec", arrow: true)
      note((147, y + 5), "phase = " + code, anchor: "south")
      note((147, y - 5), "ack = " + ack, anchor: "south")
    }
  })

  section("transitions", {
    wire("idle.out", "isolate.in", arrow: true)
    note((ci, 140), "clear_i", anchor: "west")
    wire("isolate.out", "clear.in", arrow: true)
    note((ci, 100), "isolate_ack_i && ack == 3'b001, twice in a row", anchor: "west")
    wire("clear.out", "post.in", arrow: true)
    note((ci, 60), "clear_ack_i && ack == 3'b010", anchor: "west")
    wire("post.loop", (28, 45), (28, 165), "idle.loop", arrow: true)
    note((28, 80), "ack == 3'b100", anchor: "east")
  })

  section("reset", {
    wire((xw, 155), "idle.rst", arrow: true)
    flag((xw, 155), "rst_ni low, ClearOnAsyncReset = 0")
    wire((xw, 115), "isolate.rst", arrow: true)
    flag((xw, 115), "rst_ni low, ClearOnAsyncReset = 1")
  })

  note((xw, 14), "Each side is initiator and receiver at once: the other direction runs the same sequence with the clocks swapped.", anchor: "west")
  note((xw, 4), "The receiver isolates from the first phase sample other than IDLE until IDLE is stable.", anchor: "west")
  note((xw, 9), "The synchronizers of phase and ack exist once per direction and are repeated here per phase.", anchor: "west")
})

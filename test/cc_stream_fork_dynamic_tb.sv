// Copyright 2020 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

// Authors:
// - Andreas Kurth <akurth@iis.ee.ethz.ch>

module cc_stream_fork_dynamic_case #(
  parameter int unsigned NumOup = 4,
  parameter int unsigned NumRandom = 256
) (
  output bit done_o
);
  timeunit 1ns;
  timeprecision 1ps;

  typedef logic [NumOup-1:0] mask_t;

  bit clk = 0;
  bit rst_n = 0;
  always #5ns clk = ~clk;

  logic clr, valid, ready, sel_valid, sel_ready;
  mask_t sel, out_valid, out_ready;
  bit [31:0] rng = 32'hccef_2884 + NumOup;
  int unsigned n_transactions, n_delivered, n_empty_masks, n_partial_cycles;

  cc_stream_fork_dynamic #(.NumOup(NumOup)) dut (
    .clk_i(clk), .rst_ni(rst_n), .clr_i(clr), .valid_i(valid), .ready_o(ready),
    .sel_i(sel), .sel_valid_i(sel_valid), .sel_ready_o(sel_ready),
    .valid_o(out_valid), .ready_i(out_ready)
  );

  function automatic bit [31:0] random_word();
    rng = (32'd1664525 * rng) + 32'd1013904223;
    return rng;
  endfunction

  // Sources keep each VALID and selection stable until its handshake. Sinks
  // assert READY independently and may finish on different clock edges.
  task automatic transaction(mask_t selection, int data_delay, int selection_delay);
    mask_t delivered, fired, was_stalled;
    bit data_done, selection_done;
    delivered = '0;
    was_stalled = '0;

    for (int cycle = 0; cycle < 50; cycle++) begin
      @(negedge clk);
      valid = cycle >= data_delay;
      sel_valid = cycle >= selection_delay;
      sel = selection;
      // Force one service opportunity per eight cycles to avoid testbench starvation.
      out_ready = (cycle % 8 == 7) ? '1 : mask_t'(random_word() >> 16);

      @(posedge clk);
      fired = out_valid & out_ready;
      data_done = valid && ready;
      selection_done = sel_valid && sel_ready;

      if ((out_valid & ~selection) != '0)
        $fatal(1, "%0d sinks: VALID leaked outside selection %b", NumOup, selection);
      if ((out_valid & delivered) != '0)
        $fatal(1, "%0d sinks: already-serviced output reasserted VALID", NumOup);
      if ((out_valid & was_stalled) !== was_stalled)
        $fatal(1, "%0d sinks: output VALID dropped under backpressure", NumOup);
      if ((!valid || !sel_valid) && (out_valid != '0 || data_done || selection_done))
        $fatal(1, "%0d sinks: partial input pair produced a handshake or output", NumOup);
      if (data_done != selection_done)
        $fatal(1, "%0d sinks: data and selection inputs did not handshake together", NumOup);

      delivered |= fired;
      n_delivered += $countones(fired);
      was_stalled = out_valid & ~out_ready;
      if (delivered != '0 && delivered != selection) n_partial_cycles++;
      if (data_done) begin
        if (delivered !== selection)
          $fatal(1, "%0d sinks: completed with delivered=%b expected=%b",
                 NumOup, delivered, selection);
        n_transactions++;
        if (selection == '0) n_empty_masks++;
        return;
      end
    end
    $fatal(1, "%0d sinks: transaction timed out for mask %b", NumOup, selection);
  endtask

  task automatic clear_and_replay();
    mask_t first_sink;
    first_sink = mask_t'(1);
    @(negedge clk);
    valid = 1;
    sel_valid = 1;
    sel = '1;
    // For multiple sinks leave one delivery recorded before clear; for one
    // sink keep its sole request stalled when clear is asserted.
    out_ready = (NumOup > 1) ? first_sink : '0;
    @(posedge clk);
    if (ready || sel_ready || (out_valid & out_ready) !== out_ready)
      $fatal(1, "%0d sinks: failed to create an incomplete fork", NumOup);

    @(negedge clk);
    clr = 1;
    valid = 0;
    sel_valid = 0;
    out_ready = '0;
    @(posedge clk);
    if (out_valid != '0 || ready || sel_ready)
      $fatal(1, "%0d sinks: cleared transaction was still active", NumOup);

    @(negedge clk);
    clr = 0;
    // The first sink must participate again, despite the prior partial delivery.
    transaction('1, 0, 0);
  endtask

  initial begin
    int data_delay, selection_delay;
    mask_t mask;
    clr = 0;
    valid = 0;
    sel_valid = 0;
    sel = '0;
    out_ready = '0;
    done_o = 0;
    repeat (2) @(negedge clk);
    rst_n = 1;

    // Exhaust every mask in both source arrival orders.
    for (int m = 0; m < (1 << NumOup); m++) begin
      transaction(mask_t'(m), 0, 3);
      transaction(mask_t'(m), 3, 0);
    end

    for (int i = 0; i < NumRandom; i++) begin
      mask = mask_t'(random_word() >> 24);
      data_delay = int'((random_word() >> 16) % 4);
      selection_delay = int'((random_word() >> 16) % 4);
      transaction(mask, data_delay, selection_delay);
    end
    clear_and_replay();
    @(negedge clk);
    valid = 0;
    sel_valid = 0;
    out_ready = '1;
    @(posedge clk);
    if (out_valid != '0 || ready || sel_ready)
      $fatal(1, "%0d sinks: idle DUT emitted a handshake", NumOup);

    if (n_transactions != 2*(1 << NumOup) + NumRandom + 1 || n_empty_masks < 2 ||
        (NumOup > 1 && n_partial_cycles == 0))
      $fatal(1, "%0d sinks: insufficient scoreboard scenario coverage", NumOup);
    $display("PASS: NumOup=%0d transactions=%0d deliveries=%0d empty_masks=%0d partial_cycles=%0d",
             NumOup, n_transactions, n_delivered, n_empty_masks, n_partial_cycles);
    done_o = 1;
  end
endmodule

module cc_stream_fork_dynamic_tb;
  timeunit 1ns;
  timeprecision 1ps;
  wire single_done, quad_done;

  cc_stream_fork_dynamic_case #(.NumOup(1)) i_single (.done_o(single_done));
  cc_stream_fork_dynamic_case #(.NumOup(4)) i_quad (.done_o(quad_done));

  initial begin
    wait (single_done && quad_done);
    $finish;
  end

  initial begin
    #200us;
    $fatal(1, "cc_stream_fork_dynamic regression timed out");
  end
endmodule

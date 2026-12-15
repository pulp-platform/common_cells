// Copyright 2026 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51

module cc_stream_throttle_tb #(
  parameter int unsigned MaxNumPending = 4
);
  timeunit 1ns;
  timeprecision 1ps;

  typedef logic [cc_pkg::cnt_width(MaxNumPending)-1:0] credit_t;
  bit clk, rst_n, clr, req_valid, req_ready, rsp_valid;
  logic valid, ready;
  credit_t credit = 0;

  always #5ns clk = ~clk;

  cc_stream_throttle #(.MaxNumPending(MaxNumPending)) dut (
    .clk_i(clk), .rst_ni(rst_n), .clr_i(clr),
    .req_valid_i(req_valid), .req_valid_o(valid),
    .req_ready_i(req_ready), .req_ready_o(ready),
    .rsp_valid_i(rsp_valid), .rsp_ready_i(1'b1), .credit_i(credit)
  );

  task automatic step(int unsigned limit, bit accept, bit respond, bit available);
    @(negedge clk);
    clr = 0;
    req_valid = 1;
    credit = credit_t'(limit);
    req_ready = accept;
    rsp_valid = respond;
    @(posedge clk);
    if (valid !== available || ready !== (accept && available))
      $fatal(1, "limit=%0d valid=%b ready=%b expected valid=%b ready=%b",
             limit, valid, ready, available, accept && available);
  endtask

  initial begin
    if (cc_pkg::cnt_width(0) != 1 || cc_pkg::cnt_width(32'hffff_ffff) != 32)
      $fatal(1, "Incorrect count width at unsigned limits");

    repeat (2) @(negedge clk);
    rst_n = 1;
    step(0, 1, 0, 0);
    step(MaxNumPending, 0, 0, 1);
    step(1, 1, 0, 1);
    repeat (MaxNumPending - 1) step(MaxNumPending, 1, 0, 1);
    step(MaxNumPending, 1, 0, 0);
    step(MaxNumPending, 1, 1, 0);
    step(MaxNumPending, 1, 1, 1);
    step(MaxNumPending, 1, 0, 1);
    repeat (MaxNumPending) step(0, 1, 1, 0);
    step(1, 1, 0, 1);
    @(negedge clk);
    clr = 1;
    req_valid = 0;
    step(1, 1, 0, 1);
    $display("PASS MaxNumPending=%0d", MaxNumPending);
    $finish;
  end
endmodule

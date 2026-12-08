// SPDX-License-Identifier: SHL-0.51
module cc_lfsr_16bit_tb;
  localparam int Period = 65535;
  bit clk;
  logic rst_n, clear, enable;
  logic [15:0] way_oh;
  logic [3:0] way_bin;
  bit [65535:0] seen;

  always #5 clk = ~clk;

  cc_lfsr_16bit dut (
    .clk_i(clk), .rst_ni(rst_n), .clr_i(clear), .en_i(enable),
    .refill_way_oh_o(way_oh), .refill_way_bin_o(way_bin)
  );

  task automatic step;
    @(negedge clk);
  endtask

  initial begin
    rst_n = 1'b0;
    clear = 1'b0;
    enable = 1'b0;
    step();
    rst_n = 1'b1;
    step();
    if (dut.shift_q !== 16'h0000) $fatal(1, "Reset seed not loaded");
    for (int i = 0; i < Period; i++) begin
      if ($isunknown(dut.shift_q) || seen[dut.shift_q])
        $fatal(1, "Invalid or repeated state at step %0d: %h", i, dut.shift_q);
      seen[dut.shift_q] = 1'b1;
      if (way_bin !== dut.shift_q[3:0] || way_oh !== (16'b1 << way_bin))
        $fatal(1, "Output encoding mismatch at step %0d", i);
      enable = 1'b1;
      step();
    end
    if (dut.shift_q !== 16'h0000 || seen[16'hffff])
      $fatal(1, "Did not return to seed after %0d steps", Period);
    step();
    enable = 1'b0;
    step();
    if (dut.shift_q !== 16'h0001) $fatal(1, "Enable did not hold state");
    clear = 1'b1;
    step();
    if (dut.shift_q !== 16'h0000) $fatal(1, "Clear did not restore seed");
    $display("PASS: %0d unique states, reset, clear, hold, and outputs", Period);
    $finish;
  end
endmodule

// Copyright 2022 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51
//
// Thomas Benz <tbenz@ethz.ch>

`include "common_cells/assertions.svh"
`include "common_cells/registers.svh"

/// Limit outstanding requests on a ready/valid bus. Responses must be in order or
/// indistinguishable. Lowering the limit lets outstanding requests drain.
module cc_stream_throttle #(
    /// Inclusive upper bound on credit_i. Must be at least one.
    parameter int unsigned MaxNumPending = 1,
    /// The width of the credit counter (*DO NOT OVERWRITE*)
    localparam int unsigned CntWidth = cc_pkg::cnt_width(MaxNumPending),
    /// The type of the credit counter (*DO NOT OVERWRITE*)
    localparam type credit_t = logic [CntWidth-1:0]
) (
    /// Clock
    input  logic clk_i,
    /// Asynchronous reset active low
    input  logic rst_ni,
    /// Synchronously clear the outstanding count. Both endpoints must flush stalled
    /// and outstanding requests together. No responses to flushed requests may follow.
    input  logic clr_i,

    /// Request valid in
    input  logic    req_valid_i,
    /// Request valid out
    output logic    req_valid_o,
    /// Request ready in
    input  logic    req_ready_i,
    /// Request ready out
    output logic    req_ready_o,

    /// Response valid in
    input  logic    rsp_valid_i,
    /// Response ready in
    input  logic    rsp_ready_i,

    /// Runtime limit on outstanding requests, from zero to MaxNumPending inclusive.
    /// Zero blocks new requests. While req_valid_o is stalled, credit_i must remain
    /// above the outstanding count through the handshake unless clr_i flushes the request.
    input  credit_t credit_i
);

    // we use a credit counter to keep track of how many transfers are pending at any point in
    // time. Valid is passed-through if there is credit.
    credit_t credit_d, credit_q;

    // we have credit available
    logic credit_available;

    // implement the counter. If credit is available let the valid pass, else block it. Increment
    // the counter once a request happens, decrement once a response arrives. Assumes in-order
    // responses.
    always_comb begin : proc_credit_counter

        // default: keep state
        credit_d = credit_q;

        // on valid outgoing request: count up
        if (req_ready_o & req_valid_o) begin
            credit_d = credit_d + 'd1;
        end

        // on valid response: count down
        if (rsp_valid_i & rsp_ready_i) begin
            credit_d = credit_d - 'd1;
        end
    end

    assign credit_available = credit_q < credit_i;
    assign req_valid_o = req_valid_i & credit_available;
    assign req_ready_o = req_ready_i & credit_available;

    // state
    `FFARNC(credit_q, credit_d, clr_i, '0, clk_i, rst_ni)

    `ifndef COMMON_CELLS_ASSERTS_OFF
    `ASSERT_INIT(max_pending, MaxNumPending > 0, "MaxNumPending must be positive.")
    if (credit_t'(MaxNumPending) != '1) begin : gen_credit_range
        `ASSERT(credit_range, credit_i <= credit_t'(MaxNumPending), clk_i, !rst_ni,
                "credit_i exceeds MaxNumPending.")
    end
    `ASSERT(stalled_credit, req_valid_o && !req_ready_i |=> credit_available,
            clk_i, !rst_ni || clr_i, "Credit withdrawn from a stalled request.")
    `endif
endmodule : cc_stream_throttle

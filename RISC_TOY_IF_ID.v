// Project 2 | RISC Toy
// rev.2: IF, ID, IF/ID, ID/EX, RAW stall. EX/MEM/WB are stubs (section 5).
module RISC_TOY (
    input  wire        CLK,
    input  wire        RSTN,
    output wire        IREQ,
    output wire [29:0] IADDR,
    input  wire [31:0] INSTR,
    output wire        DREQ,
    output wire        DRW,
    output wire [29:0] DADDR,
    output wire [31:0] DWDATA,
    input  wire [31:0] DRDATA
);
    localparam [4:0] OP_ADDI = 5'd0,  OP_ANDI = 5'd1,  OP_ORI = 5'd2,
                     OP_MOVI = 5'd3,  OP_ADD  = 5'd4,  OP_SUB = 5'd5,
                     OP_NEG  = 5'd6,  OP_NOT  = 5'd7,  OP_AND = 5'd8,
                     OP_OR   = 5'd9,  OP_XOR  = 5'd10, OP_LSR = 5'd11,
                     OP_ASR  = 5'd12, OP_SHL  = 5'd13, OP_ROR = 5'd14,
                     OP_BR   = 5'd15, OP_BRL  = 5'd16, OP_J   = 5'd17,
                     OP_JL   = 5'd18, OP_LD   = 5'd19, OP_LDR = 5'd20,
                     OP_ST   = 5'd21, OP_STR  = 5'd22;

    // ---------------------------------------------------------------------
    // 0. Register file (original REGFILE.v)
    // ---------------------------------------------------------------------
    wire [4:0]  read_addr_a, read_addr_b, write_addr;
    wire [31:0] read_data_a, read_data_b, write_data;
    wire        write_enable;
    REGFILE RegFile (
        .CLK(CLK), .RSTN(RSTN),
        .read_addr_a(read_addr_a), .read_addr_b(read_addr_b),
        .read_data_a(read_data_a), .read_data_b(read_data_b),
        .write_enable(write_enable), .write_addr(write_addr), .write_data(write_data)
    );

    // ---------------------------------------------------------------------
    // 1. Stage interface
    // ---------------------------------------------------------------------
    wire        ex_jump;      // EX: taken control transfer
    wire [31:0] ex_target;    // EX: byte target
    wire        ex_hold;      // ID/EX cannot advance
    wire        ex_mem_valid, ex_mem_reg_write;
    wire [4:0]  ex_mem_ra;    // MEM: write not yet visible to ID
    wire        mem_hold;
    wire        wb_we;
    wire [4:0]  wb_ra;
    wire [31:0] wb_data;

    wire        redirect;     // taken transfer leaves EX this edge
    wire        id_stall;     // RAW hazard: hold ID, bubble into EX
    wire        id_take;      // IF/ID moves into ID/EX this edge

    // ---------------------------------------------------------------------
    // 2. IF
    // INSTR holds its value until the next accepted fetch, so it is used as
    // a one-entry response buffer tagged by fetch_pending/fetch_req_pc.
    // Delay slot = oldest fetched word (IF/ID, else INSTR, else fetch_pc);
    // everything younger is wrong path.
    // ---------------------------------------------------------------------
    reg [31:0] fetch_pc;       // next sequential PC to request
    reg [31:0] fetch_req_pc;   // PC of the word on INSTR
    reg        fetch_pending;  // INSTR not yet moved to IF/ID
    reg [31:0] if_id_pc, if_id_instr;
    reg        if_id_valid;

    wire slot_fetched = if_id_valid || fetch_pending;

    // On redirect with a valid IF/ID (the slot), INSTR is wrong path: drop it.
    wire move_pending = fetch_pending &&
                        (!if_id_valid || (id_take && !redirect));

    // Request the target in the redirect cycle if the slot is already fetched.
    wire [31:0] req_pc    = (redirect && slot_fetched) ? ex_target : fetch_pc;
    wire        req_room  = !fetch_pending || move_pending || redirect;
    wire        req_legal = (req_pc[31:12] == 20'b0) && (req_pc[1:0] == 2'b00);

    assign IREQ  = RSTN && req_room && req_legal;
    assign IADDR = req_pc[29:0];   // byte address (memory selects [11:2])

    always @(posedge CLK or negedge RSTN) begin
        if (!RSTN) begin
            fetch_pc      <= 32'b0;
            fetch_req_pc  <= 32'b0;
            fetch_pending <= 1'b0;
            if_id_pc      <= 32'b0;
            if_id_instr   <= 32'b0;
            if_id_valid   <= 1'b0;
        end else begin
            if (IREQ) begin
                fetch_pending <= 1'b1;
                fetch_req_pc  <= req_pc;
                fetch_pc      <= (redirect && !slot_fetched) ? ex_target
                                                             : req_pc + 32'd4;
            end else begin
                if (move_pending || redirect)
                    fetch_pending <= 1'b0;
                if (redirect)
                    fetch_pc <= ex_target;
            end

            if (move_pending) begin
                if_id_pc    <= fetch_req_pc;
                if_id_instr <= INSTR;
                if_id_valid <= 1'b1;
            end else if (id_take) begin
                if_id_valid <= 1'b0;
            end
        end
    end

    // ---------------------------------------------------------------------
    // 3. ID
    // ---------------------------------------------------------------------
    wire [4:0]  id_opcode = if_id_instr[31:27];
    wire [4:0]  id_ra     = if_id_instr[26:22];
    wire [4:0]  id_rb     = if_id_instr[21:17];
    wire [4:0]  id_rc     = if_id_instr[16:12];
    wire [16:0] id_imm17  = if_id_instr[16:0];
    wire [21:0] id_imm22  = if_id_instr[21:0];
    wire [4:0]  id_shamt  = if_id_instr[4:0];
    wire        id_i      = if_id_instr[5];
    wire [2:0]  id_cond   = if_id_instr[2:0];

    // id_use_*: real source registers only (unused fields are not hazards).
    reg id_use_ra, id_use_rb, id_use_rc, id_reg_write, id_store;
    wire cond_uses_b = (id_cond >= 3'd1) && (id_cond <= 3'd5);
    wire cond_uses_c = (id_cond >= 3'd2) && (id_cond <= 3'd5);
    wire rb_is_abs   = (id_rb == 5'd31);   // LD/ST: EA = U17

    always @(*) begin
        id_use_ra = 1'b0; id_use_rb = 1'b0; id_use_rc = 1'b0;
        id_reg_write = 1'b0; id_store = 1'b0;
        case (id_opcode)
            OP_ADDI, OP_ANDI, OP_ORI:
                begin id_use_rb = 1'b1; id_reg_write = 1'b1; end
            OP_MOVI:
                id_reg_write = 1'b1;
            OP_ADD, OP_SUB, OP_AND, OP_OR, OP_XOR:
                begin id_use_rb = 1'b1; id_use_rc = 1'b1; id_reg_write = 1'b1; end
            OP_NEG, OP_NOT:
                begin id_use_rc = 1'b1; id_reg_write = 1'b1; end
            OP_LSR, OP_ASR, OP_SHL, OP_ROR:
                begin id_use_rb = 1'b1; id_use_rc = id_i; id_reg_write = 1'b1; end
            OP_BR:
                begin id_use_rb = cond_uses_b; id_use_rc = cond_uses_c; end
            OP_BRL:  // link is written even when not taken
                begin id_use_rb = cond_uses_b; id_use_rc = cond_uses_c;
                      id_reg_write = 1'b1; end
            OP_J:
                ;
            OP_JL, OP_LDR:
                id_reg_write = 1'b1;
            OP_LD:
                begin id_use_rb = !rb_is_abs; id_reg_write = 1'b1; end
            OP_ST:   // store data is R[ra]
                begin id_use_ra = 1'b1; id_use_rb = !rb_is_abs; id_store = 1'b1; end
            OP_STR:
                begin id_use_ra = 1'b1; id_store = 1'b1; end
            default: ;
        endcase
    end

    // Stores read ra/rb, all others rb/rc.
    assign read_addr_a = id_store ? id_ra : id_rb;
    assign read_addr_b = id_store ? id_rb : id_rc;

    // WB-to-ID bypass: REGFILE writes on the same edge ID/EX captures.
    wire [31:0] rf_a = (write_enable && (write_addr == read_addr_a)) ?
                       write_data : read_data_a;
    wire [31:0] rf_b = (write_enable && (write_addr == read_addr_b)) ?
                       write_data : read_data_b;

    // Unused operands are 0.
    wire [31:0] id_ra_val = id_use_ra ? rf_a : 32'b0;
    wire [31:0] id_rb_val = id_use_rb ? (id_store ? rf_b : rf_a) : 32'b0;
    wire [31:0] id_rc_val = id_use_rc ? rf_b : 32'b0;

    // ---------------------------------------------------------------------
    // 4. Hazard detection and ID/EX
    // ---------------------------------------------------------------------
    reg        id_ex_valid;
    reg [31:0] id_ex_pc;
    reg [4:0]  id_ex_opcode, id_ex_ra, id_ex_rb, id_ex_rc;
    reg [31:0] id_ex_ra_val, id_ex_rb_val, id_ex_rc_val;
    reg [16:0] id_ex_imm17;
    reg [21:0] id_ex_imm22;
    reg [4:0]  id_ex_shamt;
    reg        id_ex_i;
    reg [2:0]  id_ex_cond;
    reg        id_ex_use_ra, id_ex_use_rb, id_ex_use_rc;
    reg        id_ex_reg_write;

    wire ex_reg_write = id_ex_reg_write;

    // No EX/MEM forwarding yet: stall while the producer is in EX or MEM.
    wire hazard_ex  = id_ex_valid && id_ex_reg_write &&
                      ((id_use_ra && (id_ra == id_ex_ra)) ||
                       (id_use_rb && (id_rb == id_ex_ra)) ||
                       (id_use_rc && (id_rc == id_ex_ra)));
    wire hazard_mem = ex_mem_valid && ex_mem_reg_write &&
                      ((id_use_ra && (id_ra == ex_mem_ra)) ||
                       (id_use_rb && (id_rb == ex_mem_ra)) ||
                       (id_use_rc && (id_rc == ex_mem_ra)));

    // Priority: ex_hold > id_stall > issue.
    assign id_stall = if_id_valid && (hazard_ex || hazard_mem);
    assign redirect = id_ex_valid && ex_jump && !ex_hold;
    assign id_take  = if_id_valid && !ex_hold && !id_stall;

    always @(posedge CLK or negedge RSTN) begin
        if (!RSTN) begin
            id_ex_valid     <= 1'b0;
            id_ex_pc        <= 32'b0;
            id_ex_opcode    <= 5'b0;
            id_ex_ra        <= 5'b0;
            id_ex_rb        <= 5'b0;
            id_ex_rc        <= 5'b0;
            id_ex_ra_val    <= 32'b0;
            id_ex_rb_val    <= 32'b0;
            id_ex_rc_val    <= 32'b0;
            id_ex_imm17     <= 17'b0;
            id_ex_imm22     <= 22'b0;
            id_ex_shamt     <= 5'b0;
            id_ex_i         <= 1'b0;
            id_ex_cond      <= 3'b0;
            id_ex_use_ra    <= 1'b0;
            id_ex_use_rb    <= 1'b0;
            id_ex_use_rc    <= 1'b0;
            id_ex_reg_write <= 1'b0;
        end else if (!ex_hold) begin
            id_ex_valid <= id_take;   // 0 = bubble
            if (id_take) begin
                id_ex_pc        <= if_id_pc;
                id_ex_opcode    <= id_opcode;
                id_ex_ra        <= id_ra;
                id_ex_rb        <= id_rb;
                id_ex_rc        <= id_rc;
                id_ex_ra_val    <= id_ra_val;
                id_ex_rb_val    <= id_rb_val;
                id_ex_rc_val    <= id_rc_val;
                id_ex_imm17     <= id_imm17;
                id_ex_imm22     <= id_imm22;
                id_ex_shamt     <= id_shamt;
                id_ex_i         <= id_i;
                id_ex_cond      <= id_cond;
                id_ex_use_ra    <= id_use_ra;
                id_ex_use_rb    <= id_use_rb;
                id_ex_use_rc    <= id_use_rc;
                id_ex_reg_write <= id_reg_write;
            end
        end
    end

    // ---------------------------------------------------------------------
    // 5. Stubs: EX / MEM / WB owners replace these
    // ---------------------------------------------------------------------
    // EX: ex_jump only for taken J/JL/BR/BRL. BR/BRL: B, J/JL: P+4+S22.
    assign ex_jump   = 1'b0;
    assign ex_target = 32'b0;
    assign ex_hold   = mem_hold;

    // MEM: DREQ only for valid LD/LDR/ST/STR, never re-issued on stall.
    assign ex_mem_valid     = 1'b0;
    assign ex_mem_reg_write = 1'b0;
    assign ex_mem_ra        = 5'b0;
    assign mem_hold         = 1'b0;
    assign DREQ   = 1'b0;
    assign DRW    = 1'b0;   // 0 write, 1 read
    assign DADDR  = 30'b0;  // byte address
    assign DWDATA = 32'b0;

    // WB
    assign wb_we   = 1'b0;
    assign wb_ra   = 5'b0;
    assign wb_data = 32'b0;

    assign write_enable = RSTN && wb_we;
    assign write_addr   = wb_ra;
    assign write_data   = wb_data;
endmodule

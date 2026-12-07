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
    // 5. EX / MEM / WB  (뒤쪽 담당)
    //    - 앞쪽(1~4번 구역)은 수정하지 않음.
    //    - 1번 구역에서 wire로 선언된 신호는 아래 reg(_r)를 assign으로 연결.
    //    - 메모리는 항상 1클럭 안에 응답하므로 멈출 일이 없음 → mem_hold = 0.
    // ---------------------------------------------------------------------

    // ===== 5-1. EX: 계산 =====
    // 쪽지 숫자 늘리기 (부호 확장 / 0 확장)
    wire [31:0] ex_simm17 = {{15{id_ex_imm17[16]}}, id_ex_imm17};
    wire [31:0] ex_zimm17 = {15'b0, id_ex_imm17};
    wire [31:0] ex_simm22 = {{10{id_ex_imm22[21]}}, id_ex_imm22};
    wire [31:0] ex_pc4    = id_ex_pc + 32'd4;          // 바로 다음 줄 = 링크 값

    // 시프트 양: i=1이면 rc 칸 값의 하위 5비트, i=0이면 쪽지의 shamt
    wire [4:0]  ex_sh     = id_ex_i ? id_ex_rc_val[4:0] : id_ex_shamt;
    wire [63:0] ex_ror2   = {id_ex_rb_val, id_ex_rb_val} >> ex_sh;  // ROR

    // 명령어 종류 표시
    wire ex_is_br    = (id_ex_opcode == OP_BR)  || (id_ex_opcode == OP_BRL);
    wire ex_is_j     = (id_ex_opcode == OP_J)   || (id_ex_opcode == OP_JL);
    wire ex_is_load  = (id_ex_opcode == OP_LD)  || (id_ex_opcode == OP_LDR);
    wire ex_is_store = (id_ex_opcode == OP_ST)  || (id_ex_opcode == OP_STR);
    wire ex_is_rel   = (id_ex_opcode == OP_LDR) || (id_ex_opcode == OP_STR);

    // 계산 결과 (칸에 적을 값)
    reg [31:0] ex_result;
    always @(*) begin
        ex_result = 32'b0;
        case (id_ex_opcode)
            OP_ADDI: ex_result = id_ex_rb_val + ex_simm17;
            OP_ANDI: ex_result = id_ex_rb_val & ex_simm17;
            OP_ORI:  ex_result = id_ex_rb_val | ex_simm17;
            OP_MOVI: ex_result = ex_simm17;
            OP_ADD:  ex_result = id_ex_rb_val + id_ex_rc_val;
            OP_SUB:  ex_result = id_ex_rb_val - id_ex_rc_val;
            OP_NEG:  ex_result = 32'b0 - id_ex_rc_val;
            OP_NOT:  ex_result = ~id_ex_rc_val;
            OP_AND:  ex_result = id_ex_rb_val & id_ex_rc_val;
            OP_OR:   ex_result = id_ex_rb_val | id_ex_rc_val;
            OP_XOR:  ex_result = id_ex_rb_val ^ id_ex_rc_val;
            OP_LSR:  ex_result = id_ex_rb_val >> ex_sh;
            OP_ASR:  ex_result = $signed(id_ex_rb_val) >>> ex_sh;
            OP_SHL:  ex_result = id_ex_rb_val << ex_sh;
            OP_ROR:  ex_result = ex_ror2[31:0];
            OP_BRL, OP_JL: ex_result = ex_pc4;          // 돌아올 곳
            default: ex_result = 32'b0;                 // LD 계열은 WB에서 DRDATA 사용
        endcase
    end

    // 창고 주소
    //   LDR/STR      : P+4 + signExt(imm22)
    //   LD/ST, rb=31 : zeroExt(imm17)  (절대주소)
    //   LD/ST, 그 외 : R[rb] + signExt(imm17)
    wire [31:0] ex_addr = ex_is_rel              ? (ex_pc4 + ex_simm22) :
                          (id_ex_rb == 5'd31)    ? ex_zimm17 :
                                                   (id_ex_rb_val + ex_simm17);

    // 분기 조건: rc 칸 값을 부호 있는 수로 검사
    reg ex_taken;
    always @(*) begin
        case (id_ex_cond)
            3'd0:    ex_taken = 1'b0;                     // never
            3'd1:    ex_taken = 1'b1;                     // always
            3'd2:    ex_taken = (id_ex_rc_val == 32'b0);  // zero
            3'd3:    ex_taken = (id_ex_rc_val != 32'b0);  // nonzero
            3'd4:    ex_taken = !id_ex_rc_val[31];        // plus (0 포함)
            3'd5:    ex_taken =  id_ex_rc_val[31];        // minus
            default: ex_taken = 1'b0;                     // 6, 7 예약
        endcase
    end

    // 앞쪽(IF)에 보내는 신호
    assign ex_jump   = id_ex_valid && (ex_is_j || (ex_is_br && ex_taken));
    assign ex_target = ex_is_br ? id_ex_rb_val : (ex_pc4 + ex_simm22);
    assign ex_hold   = mem_hold;

    // ===== 5-2. EX → MEM 쟁반 =====
    reg        ex_mem_valid_r, ex_mem_reg_write_r;
    reg [4:0]  ex_mem_ra_r;
    reg [31:0] ex_mem_result, ex_mem_addr, ex_mem_sdata;
    reg        ex_mem_load, ex_mem_store;

    always @(posedge CLK or negedge RSTN) begin
        if (!RSTN) begin
            ex_mem_valid_r     <= 1'b0;
            ex_mem_reg_write_r <= 1'b0;
            ex_mem_ra_r        <= 5'b0;
            ex_mem_result      <= 32'b0;
            ex_mem_addr        <= 32'b0;
            ex_mem_sdata       <= 32'b0;
            ex_mem_load        <= 1'b0;
            ex_mem_store       <= 1'b0;
        end else begin
            // invalid(버블)이면 쓰기·메모리 표시를 모두 0으로 → 아무 일도 안 함
            ex_mem_valid_r     <= id_ex_valid;
            ex_mem_reg_write_r <= id_ex_valid && id_ex_reg_write;
            ex_mem_ra_r        <= id_ex_ra;
            ex_mem_result      <= ex_result;
            ex_mem_addr        <= ex_addr;
            ex_mem_sdata       <= id_ex_ra_val;           // ST가 넣을 값 = R[ra]
            ex_mem_load        <= id_ex_valid && ex_is_load;
            ex_mem_store       <= id_ex_valid && ex_is_store;
        end
    end

    // 앞쪽 stall 검사가 보는 신호 (지금 MEM에 있는 쪽지 정보)
    assign ex_mem_valid     = ex_mem_valid_r;
    assign ex_mem_reg_write = ex_mem_reg_write_r;
    assign ex_mem_ra        = ex_mem_ra_r;

    // ===== 5-3. MEM: 창고 요청 =====
    // MEM에 1클럭만 머무르므로 같은 store가 두 번 나가지 않음.
    assign mem_hold = 1'b0;
    assign DREQ     = RSTN && (ex_mem_load || ex_mem_store);
    assign DRW      = ex_mem_load;                     // 1 읽기, 0 쓰기
    assign DADDR    = ex_mem_addr[29:0];               // byte address
    assign DWDATA   = ex_mem_sdata;

    // ===== 5-4. MEM → WB 쟁반 =====
    reg        mem_wb_reg_write;
    reg [4:0]  mem_wb_ra;
    reg [31:0] mem_wb_result;
    reg        mem_wb_load;

    always @(posedge CLK or negedge RSTN) begin
        if (!RSTN) begin
            mem_wb_reg_write <= 1'b0;
            mem_wb_ra        <= 5'b0;
            mem_wb_result    <= 32'b0;
            mem_wb_load      <= 1'b0;
        end else begin
            mem_wb_reg_write <= ex_mem_reg_write_r;    // 이미 valid와 묶여 있음
            mem_wb_ra        <= ex_mem_ra_r;
            mem_wb_result    <= ex_mem_result;
            mem_wb_load      <= ex_mem_load;
        end
    end

    // ===== 5-5. WB: 칸에 적기 =====
    // LD: MEM 끝 에지에 요청이 수락되면 WB 동안 DRDATA에 값이 있음 → 바로 사용
    assign wb_we   = mem_wb_reg_write;
    assign wb_ra   = mem_wb_ra;
    assign wb_data = mem_wb_load ? DRDATA : mem_wb_result;

    assign write_enable = RSTN && wb_we;
    assign write_addr   = wb_ra;
    assign write_data   = wb_data;
endmodule

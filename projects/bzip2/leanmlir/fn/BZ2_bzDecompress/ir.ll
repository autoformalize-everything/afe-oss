; BZ2_bzDecompress (bzlib.c:808-858), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.DState = type { ptr, i32, i8, i32, i8, i32, i32, i32, i32, i32, i8, i32, i32, i32, i32, i32, [256 x i32], i32, [257 x i32], [257 x i32], ptr, ptr, ptr, i32, i32, i32, i32, i32, [256 x i8], [16 x i8], [256 x i8], [4096 x i8], [16 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [6 x [258 x i32]], [6 x i32], i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, ptr, ptr, ptr }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }

@.str = private unnamed_addr constant [413 x i8] c"\0A\0Abzip2/libbzip2: internal error number %d.\0AThis is a bug in bzip2/libbzip2, %s.\0APlease report it to: bzip2-devel@sourceware.org.  If this happened\0Awhen you were using some program which uses libbzip2 as a\0Acomponent, you should also report this bug to the author(s)\0Aof that program.  Please make an effort to report this bug;\0Atimely and accurate bug reports eventually lead to higher\0Aquality software.  Thanks.\0A\0A\00", align 1
@.str.2 = private unnamed_addr constant [18 x i8] c" {0x%08x, 0x%08x}\00", align 1
@.str.3 = private unnamed_addr constant [2 x i8] c"]\00", align 1
@.str.4 = private unnamed_addr constant [55 x i8] c"\0A    combined CRCs: stored = 0x%08x, computed = 0x%08x\00", align 1
@stderr = external global ptr, align 8

define dso_local i32 @BZ2_bzDecompress(ptr noundef %arg) #0 {
bb:
  %i = icmp eq ptr %arg, null
  br i1 %i, label %bb124, label %bb3

bb3:                                              ; preds = %bb
  %i4 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 8
  %i5 = load ptr, ptr %i4, align 8
  %i6 = icmp eq ptr %i5, null
  br i1 %i6, label %bb124, label %bb8

bb8:                                              ; preds = %bb3
  %i9 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 0
  %i10 = load ptr, ptr %i9, align 8
  %i11 = icmp ne ptr %i10, %arg
  br i1 %i11, label %bb124, label %bb14

bb14:                                             ; preds = %bb8, %bb123
  %i15 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 1
  %i16 = load i32, ptr %i15, align 8
  %i17 = icmp eq i32 %i16, 1
  br i1 %i17, label %bb124, label %bb19

bb19:                                             ; preds = %bb14
  %i20 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 1
  %i21 = load i32, ptr %i20, align 8
  %i22 = icmp eq i32 %i21, 2
  br i1 %i22, label %bb23, label %bb91

bb23:                                             ; preds = %bb19
  %i24 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 10
  %i25 = load i8, ptr %i24, align 4
  %i26 = icmp ne i8 %i25, 0
  br i1 %i26, label %bb27, label %bb29

bb27:                                             ; preds = %bb23
  %i28 = call zeroext i8 @unRLE_obuf_to_output_SMALL(ptr noundef %i5)
  br label %bb31

bb29:                                             ; preds = %bb23
  %i30 = call zeroext i8 @unRLE_obuf_to_output_FAST(ptr noundef %i5)
  br label %bb31

bb31:                                             ; preds = %bb29, %bb27
  %.01 = phi i8 [ %i28, %bb27 ], [ %i30, %bb29 ]
  %i32 = icmp ne i8 %.01, 0
  br i1 %i32, label %bb124, label %bb34

bb34:                                             ; preds = %bb31
  %i35 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 17
  %i36 = load i32, ptr %i35, align 4
  %i37 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 51
  %i38 = load i32, ptr %i37, align 8
  %i39 = add nsw i32 %i38, 1
  %i40 = icmp eq i32 %i36, %i39
  br i1 %i40, label %bb41, label %bb124

bb41:                                             ; preds = %bb34
  %i42 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 3
  %i43 = load i32, ptr %i42, align 8
  %i44 = icmp eq i32 %i43, 0
  br i1 %i44, label %bb45, label %bb124

bb45:                                             ; preds = %bb41
  %i46 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 25
  %i47 = load i32, ptr %i46, align 8
  %i48 = xor i32 %i47, -1
  %i49 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 25
  store i32 %i48, ptr %i49, align 8
  %i50 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 12
  %i51 = load i32, ptr %i50, align 4
  %i52 = icmp sge i32 %i51, 3
  br i1 %i52, label %bb53, label %bb60

bb53:                                             ; preds = %bb45
  %i54 = load ptr, ptr @stderr, align 8
  %i55 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 23
  %i56 = load i32, ptr %i55, align 8
  %i57 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 25
  %i58 = load i32, ptr %i57, align 8
  %i59 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i54, ptr noundef @.str.2, i32 noundef %i56, i32 noundef %i58) #8
  br label %bb60

bb60:                                             ; preds = %bb53, %bb45
  %i61 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 12
  %i62 = load i32, ptr %i61, align 4
  %i63 = icmp sge i32 %i62, 2
  br i1 %i63, label %bb64, label %bb67

bb64:                                             ; preds = %bb60
  %i65 = load ptr, ptr @stderr, align 8
  %i66 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i65, ptr noundef @.str.3) #8
  br label %bb67

bb67:                                             ; preds = %bb64, %bb60
  %i68 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 25
  %i69 = load i32, ptr %i68, align 8
  %i70 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 23
  %i71 = load i32, ptr %i70, align 8
  %i72 = icmp ne i32 %i69, %i71
  br i1 %i72, label %bb124, label %bb74

bb74:                                             ; preds = %bb67
  %i75 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 26
  %i76 = load i32, ptr %i75, align 4
  %i77 = shl i32 %i76, 1
  %i78 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 26
  %i79 = load i32, ptr %i78, align 4
  %i80 = lshr i32 %i79, 31
  %i81 = or i32 %i77, %i80
  %i82 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 26
  store i32 %i81, ptr %i82, align 4
  %i83 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 25
  %i84 = load i32, ptr %i83, align 8
  %i85 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 26
  %i86 = load i32, ptr %i85, align 4
  %i87 = xor i32 %i86, %i84
  store i32 %i87, ptr %i85, align 4
  %i88 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 1
  store i32 14, ptr %i88, align 8
  br label %bb91

bb91:                                             ; preds = %bb74, %bb19
  %i92 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 1
  %i93 = load i32, ptr %i92, align 8
  %i94 = icmp sge i32 %i93, 10
  br i1 %i94, label %bb95, label %bb123

bb95:                                             ; preds = %bb91
  %i96 = call i32 @BZ2_decompress(ptr noundef %i5)
  %i97 = icmp eq i32 %i96, 4
  br i1 %i97, label %bb98, label %bb117

bb98:                                             ; preds = %bb95
  %i99 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 12
  %i100 = load i32, ptr %i99, align 4
  %i101 = icmp sge i32 %i100, 3
  br i1 %i101, label %bb102, label %bb109

bb102:                                            ; preds = %bb98
  %i103 = load ptr, ptr @stderr, align 8
  %i104 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 24
  %i105 = load i32, ptr %i104, align 4
  %i106 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 26
  %i107 = load i32, ptr %i106, align 4
  %i108 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i103, ptr noundef @.str.4, i32 noundef %i105, i32 noundef %i107) #8
  br label %bb109

bb109:                                            ; preds = %bb102, %bb98
  %i110 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 26
  %i111 = load i32, ptr %i110, align 4
  %i112 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 24
  %i113 = load i32, ptr %i112, align 4
  %i114 = icmp ne i32 %i111, %i113
  %.i96 = select i1 %i114, i32 -4, i32 %i96
  br label %bb124

bb117:                                            ; preds = %bb95
  %i118 = getelementptr inbounds %struct.DState, ptr %i5, i32 0, i32 1
  %i119 = load i32, ptr %i118, align 8
  %i120 = icmp ne i32 %i119, 2
  br i1 %i120, label %bb124, label %bb123

bb123:                                            ; preds = %bb117, %bb91
  br label %bb14

bb124:                                            ; preds = %bb117, %bb109, %bb34, %bb41, %bb67, %bb31, %bb14, %bb8, %bb3, %bb
  %.0 = phi i32 [ -2, %bb ], [ -2, %bb3 ], [ -2, %bb8 ], [ -1, %bb14 ], [ -4, %bb31 ], [ -4, %bb67 ], [ 0, %bb41 ], [ 0, %bb34 ], [ %.i96, %bb109 ], [ %i96, %bb117 ]
  ret i32 %.0
}

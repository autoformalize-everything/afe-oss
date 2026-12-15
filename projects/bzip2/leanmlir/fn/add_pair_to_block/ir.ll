; add_pair_to_block (bzlib.c:215-247), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }

@BZ2_crc32Table = external global [256 x i32], align 16

define internal void @add_pair_to_block(ptr noundef %arg) #0 {
bb:
  %i = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  %i1 = load i32, ptr %i, align 4
  %i2 = trunc i32 %i1 to i8
  br label %bb3

bb3:                                              ; preds = %bb7, %bb
  %.0 = phi i32 [ 0, %bb ], [ %i22, %bb7 ]
  %i4 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 14
  %i5 = load i32, ptr %i4, align 8
  %i6 = icmp slt i32 %.0, %i5
  br i1 %i6, label %bb7, label %bb23

bb7:                                              ; preds = %bb3
  %i8 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 26
  %i9 = load i32, ptr %i8, align 8
  %i10 = shl i32 %i9, 8
  %i11 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 26
  %i12 = load i32, ptr %i11, align 8
  %i13 = lshr i32 %i12, 24
  %i14 = zext i8 %i2 to i32
  %i15 = xor i32 %i13, %i14
  %i16 = zext i32 %i15 to i64
  %i17 = getelementptr inbounds [256 x i32], ptr @BZ2_crc32Table, i64 0, i64 %i16
  %i18 = load i32, ptr %i17, align 4
  %i19 = xor i32 %i10, %i18
  %i20 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 26
  store i32 %i19, ptr %i20, align 8
  %i22 = add nsw i32 %.0, 1
  br label %bb3, !llvm.loop !11

bb23:                                             ; preds = %bb3
  %i24 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 22
  %i25 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  %i26 = load i32, ptr %i25, align 4
  %i27 = zext i32 %i26 to i64
  %i28 = getelementptr inbounds [256 x i8], ptr %i24, i64 0, i64 %i27
  store i8 1, ptr %i28, align 1
  %i29 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 14
  %i30 = load i32, ptr %i29, align 8
  switch i32 %i30, label %bb88 [
    i32 1, label %bb31
    i32 2, label %bb41
    i32 3, label %bb60
  ]

bb31:                                             ; preds = %bb23
  %i32 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 9
  %i33 = load ptr, ptr %i32, align 8
  %i34 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i35 = load i32, ptr %i34, align 4
  %i36 = sext i32 %i35 to i64
  %i37 = getelementptr inbounds i8, ptr %i33, i64 %i36
  store i8 %i2, ptr %i37, align 1
  %i38 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i39 = load i32, ptr %i38, align 4
  %i40 = add nsw i32 %i39, 1
  store i32 %i40, ptr %i38, align 4
  br label %bb144

bb41:                                             ; preds = %bb23
  %i42 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 9
  %i43 = load ptr, ptr %i42, align 8
  %i44 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i45 = load i32, ptr %i44, align 4
  %i46 = sext i32 %i45 to i64
  %i47 = getelementptr inbounds i8, ptr %i43, i64 %i46
  store i8 %i2, ptr %i47, align 1
  %i48 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i49 = load i32, ptr %i48, align 4
  %i50 = add nsw i32 %i49, 1
  store i32 %i50, ptr %i48, align 4
  %i51 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 9
  %i52 = load ptr, ptr %i51, align 8
  %i53 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i54 = load i32, ptr %i53, align 4
  %i55 = sext i32 %i54 to i64
  %i56 = getelementptr inbounds i8, ptr %i52, i64 %i55
  store i8 %i2, ptr %i56, align 1
  %i57 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i58 = load i32, ptr %i57, align 4
  %i59 = add nsw i32 %i58, 1
  store i32 %i59, ptr %i57, align 4
  br label %bb144

bb60:                                             ; preds = %bb23
  %i61 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 9
  %i62 = load ptr, ptr %i61, align 8
  %i63 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i64 = load i32, ptr %i63, align 4
  %i65 = sext i32 %i64 to i64
  %i66 = getelementptr inbounds i8, ptr %i62, i64 %i65
  store i8 %i2, ptr %i66, align 1
  %i67 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i68 = load i32, ptr %i67, align 4
  %i69 = add nsw i32 %i68, 1
  store i32 %i69, ptr %i67, align 4
  %i70 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 9
  %i71 = load ptr, ptr %i70, align 8
  %i72 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i73 = load i32, ptr %i72, align 4
  %i74 = sext i32 %i73 to i64
  %i75 = getelementptr inbounds i8, ptr %i71, i64 %i74
  store i8 %i2, ptr %i75, align 1
  %i76 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i77 = load i32, ptr %i76, align 4
  %i78 = add nsw i32 %i77, 1
  store i32 %i78, ptr %i76, align 4
  %i79 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 9
  %i80 = load ptr, ptr %i79, align 8
  %i81 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i82 = load i32, ptr %i81, align 4
  %i83 = sext i32 %i82 to i64
  %i84 = getelementptr inbounds i8, ptr %i80, i64 %i83
  store i8 %i2, ptr %i84, align 1
  %i85 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i86 = load i32, ptr %i85, align 4
  %i87 = add nsw i32 %i86, 1
  store i32 %i87, ptr %i85, align 4
  br label %bb144

bb88:                                             ; preds = %bb23
  %i89 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 22
  %i90 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 14
  %i91 = load i32, ptr %i90, align 8
  %i92 = sub nsw i32 %i91, 4
  %i93 = sext i32 %i92 to i64
  %i94 = getelementptr inbounds [256 x i8], ptr %i89, i64 0, i64 %i93
  store i8 1, ptr %i94, align 1
  %i95 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 9
  %i96 = load ptr, ptr %i95, align 8
  %i97 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i98 = load i32, ptr %i97, align 4
  %i99 = sext i32 %i98 to i64
  %i100 = getelementptr inbounds i8, ptr %i96, i64 %i99
  store i8 %i2, ptr %i100, align 1
  %i101 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i102 = load i32, ptr %i101, align 4
  %i103 = add nsw i32 %i102, 1
  store i32 %i103, ptr %i101, align 4
  %i104 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 9
  %i105 = load ptr, ptr %i104, align 8
  %i106 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i107 = load i32, ptr %i106, align 4
  %i108 = sext i32 %i107 to i64
  %i109 = getelementptr inbounds i8, ptr %i105, i64 %i108
  store i8 %i2, ptr %i109, align 1
  %i110 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i111 = load i32, ptr %i110, align 4
  %i112 = add nsw i32 %i111, 1
  store i32 %i112, ptr %i110, align 4
  %i113 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 9
  %i114 = load ptr, ptr %i113, align 8
  %i115 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i116 = load i32, ptr %i115, align 4
  %i117 = sext i32 %i116 to i64
  %i118 = getelementptr inbounds i8, ptr %i114, i64 %i117
  store i8 %i2, ptr %i118, align 1
  %i119 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i120 = load i32, ptr %i119, align 4
  %i121 = add nsw i32 %i120, 1
  store i32 %i121, ptr %i119, align 4
  %i122 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 9
  %i123 = load ptr, ptr %i122, align 8
  %i124 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i125 = load i32, ptr %i124, align 4
  %i126 = sext i32 %i125 to i64
  %i127 = getelementptr inbounds i8, ptr %i123, i64 %i126
  store i8 %i2, ptr %i127, align 1
  %i128 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i129 = load i32, ptr %i128, align 4
  %i130 = add nsw i32 %i129, 1
  store i32 %i130, ptr %i128, align 4
  %i131 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 14
  %i132 = load i32, ptr %i131, align 8
  %i133 = sub nsw i32 %i132, 4
  %i134 = trunc i32 %i133 to i8
  %i135 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 9
  %i136 = load ptr, ptr %i135, align 8
  %i137 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i138 = load i32, ptr %i137, align 4
  %i139 = sext i32 %i138 to i64
  %i140 = getelementptr inbounds i8, ptr %i136, i64 %i139
  store i8 %i134, ptr %i140, align 1
  %i141 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i142 = load i32, ptr %i141, align 4
  %i143 = add nsw i32 %i142, 1
  store i32 %i143, ptr %i141, align 4
  br label %bb144

bb144:                                            ; preds = %bb88, %bb60, %bb41, %bb31
  ret void
}

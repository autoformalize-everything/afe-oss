; copy_input_until_stop (bzlib.c:288-329), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }

@BZ2_crc32Table = external global [256 x i32], align 16

define internal zeroext i8 @copy_input_until_stop(ptr noundef %arg) #0 {
bb:
  %i = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 1
  %i1 = load i32, ptr %i, align 8
  %i2 = icmp eq i32 %i1, 2
  br i1 %i2, label %bb4, label %bb115

bb4:                                              ; preds = %bb, %bb112
  %.0 = phi i8 [ 1, %bb112 ], [ 0, %bb ]
  %i5 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i6 = load i32, ptr %i5, align 4
  %i7 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 18
  %i8 = load i32, ptr %i7, align 8
  %i9 = icmp sge i32 %i6, %i8
  br i1 %i9, label %bb233, label %bb11

bb11:                                             ; preds = %bb4
  %i12 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i13 = load ptr, ptr %i12, align 8
  %i14 = getelementptr inbounds %struct.bz_stream, ptr %i13, i32 0, i32 1
  %i15 = load i32, ptr %i14, align 8
  %i16 = icmp eq i32 %i15, 0
  br i1 %i16, label %bb233, label %bb18

bb18:                                             ; preds = %bb11
  %i19 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i20 = load ptr, ptr %i19, align 8
  %i21 = getelementptr inbounds %struct.bz_stream, ptr %i20, i32 0, i32 0
  %i22 = load ptr, ptr %i21, align 8
  %i23 = load i8, ptr %i22, align 1
  %i24 = zext i8 %i23 to i32
  %i25 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  %i26 = load i32, ptr %i25, align 4
  %i27 = icmp ne i32 %i24, %i26
  br i1 %i27, label %bb28, label %bb64

bb28:                                             ; preds = %bb18
  %i29 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 14
  %i30 = load i32, ptr %i29, align 8
  %i31 = icmp eq i32 %i30, 1
  br i1 %i31, label %bb32, label %bb64

bb32:                                             ; preds = %bb28
  %i33 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  %i34 = load i32, ptr %i33, align 4
  %i35 = trunc i32 %i34 to i8
  %i36 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 26
  %i37 = load i32, ptr %i36, align 8
  %i38 = shl i32 %i37, 8
  %i39 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 26
  %i40 = load i32, ptr %i39, align 8
  %i41 = lshr i32 %i40, 24
  %i42 = zext i8 %i35 to i32
  %i43 = xor i32 %i41, %i42
  %i44 = zext i32 %i43 to i64
  %i45 = getelementptr inbounds [256 x i32], ptr @BZ2_crc32Table, i64 0, i64 %i44
  %i46 = load i32, ptr %i45, align 4
  %i47 = xor i32 %i38, %i46
  %i48 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 26
  store i32 %i47, ptr %i48, align 8
  %i49 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 22
  %i50 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  %i51 = load i32, ptr %i50, align 4
  %i52 = zext i32 %i51 to i64
  %i53 = getelementptr inbounds [256 x i8], ptr %i49, i64 0, i64 %i52
  store i8 1, ptr %i53, align 1
  %i54 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 9
  %i55 = load ptr, ptr %i54, align 8
  %i56 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i57 = load i32, ptr %i56, align 4
  %i58 = sext i32 %i57 to i64
  %i59 = getelementptr inbounds i8, ptr %i55, i64 %i58
  store i8 %i35, ptr %i59, align 1
  %i60 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i61 = load i32, ptr %i60, align 4
  %i62 = add nsw i32 %i61, 1
  store i32 %i62, ptr %i60, align 4
  %i63 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  store i32 %i24, ptr %i63, align 4
  br label %bb85

bb64:                                             ; preds = %bb28, %bb18
  %i65 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  %i66 = load i32, ptr %i65, align 4
  %i67 = icmp ne i32 %i24, %i66
  br i1 %i67, label %bb72, label %bb68

bb68:                                             ; preds = %bb64
  %i69 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 14
  %i70 = load i32, ptr %i69, align 8
  %i71 = icmp eq i32 %i70, 255
  br i1 %i71, label %bb72, label %bb80

bb72:                                             ; preds = %bb68, %bb64
  %i73 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  %i74 = load i32, ptr %i73, align 4
  %i75 = icmp ult i32 %i74, 256
  br i1 %i75, label %bb76, label %bb77

bb76:                                             ; preds = %bb72
  call void @add_pair_to_block(ptr noundef %arg)
  br label %bb77

bb77:                                             ; preds = %bb76, %bb72
  %i78 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  store i32 %i24, ptr %i78, align 4
  %i79 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 14
  store i32 1, ptr %i79, align 8
  br label %bb85

bb80:                                             ; preds = %bb68
  %i81 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 14
  %i82 = load i32, ptr %i81, align 8
  %i83 = add nsw i32 %i82, 1
  store i32 %i83, ptr %i81, align 8
  br label %bb85

bb85:                                             ; preds = %bb77, %bb80, %bb32
  %i86 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i87 = load ptr, ptr %i86, align 8
  %i88 = getelementptr inbounds %struct.bz_stream, ptr %i87, i32 0, i32 0
  %i89 = load ptr, ptr %i88, align 8
  %i90 = getelementptr inbounds i8, ptr %i89, i32 1
  store ptr %i90, ptr %i88, align 8
  %i91 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i92 = load ptr, ptr %i91, align 8
  %i93 = getelementptr inbounds %struct.bz_stream, ptr %i92, i32 0, i32 1
  %i94 = load i32, ptr %i93, align 8
  %i95 = add i32 %i94, -1
  store i32 %i95, ptr %i93, align 8
  %i96 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i97 = load ptr, ptr %i96, align 8
  %i98 = getelementptr inbounds %struct.bz_stream, ptr %i97, i32 0, i32 2
  %i99 = load i32, ptr %i98, align 4
  %i100 = add i32 %i99, 1
  store i32 %i100, ptr %i98, align 4
  %i101 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i102 = load ptr, ptr %i101, align 8
  %i103 = getelementptr inbounds %struct.bz_stream, ptr %i102, i32 0, i32 2
  %i104 = load i32, ptr %i103, align 4
  %i105 = icmp eq i32 %i104, 0
  br i1 %i105, label %bb106, label %bb112

bb106:                                            ; preds = %bb85
  %i107 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i108 = load ptr, ptr %i107, align 8
  %i109 = getelementptr inbounds %struct.bz_stream, ptr %i108, i32 0, i32 3
  %i110 = load i32, ptr %i109, align 8
  %i111 = add i32 %i110, 1
  store i32 %i111, ptr %i109, align 8
  br label %bb112

bb112:                                            ; preds = %bb106, %bb85
  br label %bb4

bb115:                                            ; preds = %bb, %bb228
  %.1 = phi i8 [ 1, %bb228 ], [ 0, %bb ]
  %i116 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i117 = load i32, ptr %i116, align 4
  %i118 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 18
  %i119 = load i32, ptr %i118, align 8
  %i120 = icmp sge i32 %i117, %i119
  br i1 %i120, label %bb233, label %bb122

bb122:                                            ; preds = %bb115
  %i123 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i124 = load ptr, ptr %i123, align 8
  %i125 = getelementptr inbounds %struct.bz_stream, ptr %i124, i32 0, i32 1
  %i126 = load i32, ptr %i125, align 8
  %i127 = icmp eq i32 %i126, 0
  br i1 %i127, label %bb233, label %bb129

bb129:                                            ; preds = %bb122
  %i130 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 3
  %i131 = load i32, ptr %i130, align 8
  %i132 = icmp eq i32 %i131, 0
  br i1 %i132, label %bb233, label %bb134

bb134:                                            ; preds = %bb129
  %i135 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i136 = load ptr, ptr %i135, align 8
  %i137 = getelementptr inbounds %struct.bz_stream, ptr %i136, i32 0, i32 0
  %i138 = load ptr, ptr %i137, align 8
  %i139 = load i8, ptr %i138, align 1
  %i140 = zext i8 %i139 to i32
  %i141 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  %i142 = load i32, ptr %i141, align 4
  %i143 = icmp ne i32 %i140, %i142
  br i1 %i143, label %bb144, label %bb180

bb144:                                            ; preds = %bb134
  %i145 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 14
  %i146 = load i32, ptr %i145, align 8
  %i147 = icmp eq i32 %i146, 1
  br i1 %i147, label %bb148, label %bb180

bb148:                                            ; preds = %bb144
  %i149 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  %i150 = load i32, ptr %i149, align 4
  %i151 = trunc i32 %i150 to i8
  %i152 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 26
  %i153 = load i32, ptr %i152, align 8
  %i154 = shl i32 %i153, 8
  %i155 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 26
  %i156 = load i32, ptr %i155, align 8
  %i157 = lshr i32 %i156, 24
  %i158 = zext i8 %i151 to i32
  %i159 = xor i32 %i157, %i158
  %i160 = zext i32 %i159 to i64
  %i161 = getelementptr inbounds [256 x i32], ptr @BZ2_crc32Table, i64 0, i64 %i160
  %i162 = load i32, ptr %i161, align 4
  %i163 = xor i32 %i154, %i162
  %i164 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 26
  store i32 %i163, ptr %i164, align 8
  %i165 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 22
  %i166 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  %i167 = load i32, ptr %i166, align 4
  %i168 = zext i32 %i167 to i64
  %i169 = getelementptr inbounds [256 x i8], ptr %i165, i64 0, i64 %i168
  store i8 1, ptr %i169, align 1
  %i170 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 9
  %i171 = load ptr, ptr %i170, align 8
  %i172 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i173 = load i32, ptr %i172, align 4
  %i174 = sext i32 %i173 to i64
  %i175 = getelementptr inbounds i8, ptr %i171, i64 %i174
  store i8 %i151, ptr %i175, align 1
  %i176 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i177 = load i32, ptr %i176, align 4
  %i178 = add nsw i32 %i177, 1
  store i32 %i178, ptr %i176, align 4
  %i179 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  store i32 %i140, ptr %i179, align 4
  br label %bb201

bb180:                                            ; preds = %bb144, %bb134
  %i181 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  %i182 = load i32, ptr %i181, align 4
  %i183 = icmp ne i32 %i140, %i182
  br i1 %i183, label %bb188, label %bb184

bb184:                                            ; preds = %bb180
  %i185 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 14
  %i186 = load i32, ptr %i185, align 8
  %i187 = icmp eq i32 %i186, 255
  br i1 %i187, label %bb188, label %bb196

bb188:                                            ; preds = %bb184, %bb180
  %i189 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  %i190 = load i32, ptr %i189, align 4
  %i191 = icmp ult i32 %i190, 256
  br i1 %i191, label %bb192, label %bb193

bb192:                                            ; preds = %bb188
  call void @add_pair_to_block(ptr noundef %arg)
  br label %bb193

bb193:                                            ; preds = %bb192, %bb188
  %i194 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  store i32 %i140, ptr %i194, align 4
  %i195 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 14
  store i32 1, ptr %i195, align 8
  br label %bb201

bb196:                                            ; preds = %bb184
  %i197 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 14
  %i198 = load i32, ptr %i197, align 8
  %i199 = add nsw i32 %i198, 1
  store i32 %i199, ptr %i197, align 8
  br label %bb201

bb201:                                            ; preds = %bb193, %bb196, %bb148
  %i202 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i203 = load ptr, ptr %i202, align 8
  %i204 = getelementptr inbounds %struct.bz_stream, ptr %i203, i32 0, i32 0
  %i205 = load ptr, ptr %i204, align 8
  %i206 = getelementptr inbounds i8, ptr %i205, i32 1
  store ptr %i206, ptr %i204, align 8
  %i207 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i208 = load ptr, ptr %i207, align 8
  %i209 = getelementptr inbounds %struct.bz_stream, ptr %i208, i32 0, i32 1
  %i210 = load i32, ptr %i209, align 8
  %i211 = add i32 %i210, -1
  store i32 %i211, ptr %i209, align 8
  %i212 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i213 = load ptr, ptr %i212, align 8
  %i214 = getelementptr inbounds %struct.bz_stream, ptr %i213, i32 0, i32 2
  %i215 = load i32, ptr %i214, align 4
  %i216 = add i32 %i215, 1
  store i32 %i216, ptr %i214, align 4
  %i217 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i218 = load ptr, ptr %i217, align 8
  %i219 = getelementptr inbounds %struct.bz_stream, ptr %i218, i32 0, i32 2
  %i220 = load i32, ptr %i219, align 4
  %i221 = icmp eq i32 %i220, 0
  br i1 %i221, label %bb222, label %bb228

bb222:                                            ; preds = %bb201
  %i223 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i224 = load ptr, ptr %i223, align 8
  %i225 = getelementptr inbounds %struct.bz_stream, ptr %i224, i32 0, i32 3
  %i226 = load i32, ptr %i225, align 8
  %i227 = add i32 %i226, 1
  store i32 %i227, ptr %i225, align 8
  br label %bb228

bb228:                                            ; preds = %bb222, %bb201
  %i229 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 3
  %i230 = load i32, ptr %i229, align 8
  %i231 = add i32 %i230, -1
  store i32 %i231, ptr %i229, align 8
  br label %bb115

bb233:                                            ; preds = %bb115, %bb122, %bb129, %bb4, %bb11
  %.2 = phi i8 [ %.0, %bb11 ], [ %.0, %bb4 ], [ %.1, %bb129 ], [ %.1, %bb122 ], [ %.1, %bb115 ]
  ret i8 %.2
}

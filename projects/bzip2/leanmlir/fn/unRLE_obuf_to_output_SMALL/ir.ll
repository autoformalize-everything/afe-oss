; unRLE_obuf_to_output_SMALL (bzlib.c:705-804), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.DState = type { ptr, i32, i8, i32, i8, i32, i32, i32, i32, i32, i8, i32, i32, i32, i32, i32, [256 x i32], i32, [257 x i32], [257 x i32], ptr, ptr, ptr, i32, i32, i32, i32, i32, [256 x i8], [16 x i8], [256 x i8], [4096 x i8], [16 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [6 x [258 x i32]], [6 x i32], i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, ptr, ptr, ptr }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }

@BZ2_crc32Table = external global [256 x i32], align 16
@BZ2_rNums = external global [512 x i32], align 16

define internal zeroext i8 @unRLE_obuf_to_output_SMALL(ptr noundef %arg) #0 {
bb:
  %i = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 4
  %i1 = load i8, ptr %i, align 4
  %i2 = icmp ne i8 %i1, 0
  br i1 %i2, label %bb4, label %bb515

bb4:                                              ; preds = %bb332, %bb241, %bb150, %bb, %bb499, %bb359, %bb268, %bb177
  br label %bb5

bb5:                                              ; preds = %bb68, %bb4
  %i6 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i7 = load ptr, ptr %i6, align 8
  %i8 = getelementptr inbounds %struct.bz_stream, ptr %i7, i32 0, i32 5
  %i9 = load i32, ptr %i8, align 8
  %i10 = icmp eq i32 %i9, 0
  br i1 %i10, label %bb870, label %bb12

bb12:                                             ; preds = %bb5
  %i13 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  %i14 = load i32, ptr %i13, align 8
  %i15 = icmp eq i32 %i14, 0
  br i1 %i15, label %bb69, label %bb17

bb17:                                             ; preds = %bb12
  %i18 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 2
  %i19 = load i8, ptr %i18, align 4
  %i20 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i21 = load ptr, ptr %i20, align 8
  %i22 = getelementptr inbounds %struct.bz_stream, ptr %i21, i32 0, i32 4
  %i23 = load ptr, ptr %i22, align 8
  store i8 %i19, ptr %i23, align 1
  %i24 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 25
  %i25 = load i32, ptr %i24, align 8
  %i26 = shl i32 %i25, 8
  %i27 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 25
  %i28 = load i32, ptr %i27, align 8
  %i29 = lshr i32 %i28, 24
  %i30 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 2
  %i31 = load i8, ptr %i30, align 4
  %i32 = zext i8 %i31 to i32
  %i33 = xor i32 %i29, %i32
  %i34 = zext i32 %i33 to i64
  %i35 = getelementptr inbounds [256 x i32], ptr @BZ2_crc32Table, i64 0, i64 %i34
  %i36 = load i32, ptr %i35, align 4
  %i37 = xor i32 %i26, %i36
  %i38 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 25
  store i32 %i37, ptr %i38, align 8
  %i39 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  %i40 = load i32, ptr %i39, align 8
  %i41 = add nsw i32 %i40, -1
  store i32 %i41, ptr %i39, align 8
  %i42 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i43 = load ptr, ptr %i42, align 8
  %i44 = getelementptr inbounds %struct.bz_stream, ptr %i43, i32 0, i32 4
  %i45 = load ptr, ptr %i44, align 8
  %i46 = getelementptr inbounds i8, ptr %i45, i32 1
  store ptr %i46, ptr %i44, align 8
  %i47 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i48 = load ptr, ptr %i47, align 8
  %i49 = getelementptr inbounds %struct.bz_stream, ptr %i48, i32 0, i32 5
  %i50 = load i32, ptr %i49, align 8
  %i51 = add i32 %i50, -1
  store i32 %i51, ptr %i49, align 8
  %i52 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i53 = load ptr, ptr %i52, align 8
  %i54 = getelementptr inbounds %struct.bz_stream, ptr %i53, i32 0, i32 6
  %i55 = load i32, ptr %i54, align 4
  %i56 = add i32 %i55, 1
  store i32 %i56, ptr %i54, align 4
  %i57 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i58 = load ptr, ptr %i57, align 8
  %i59 = getelementptr inbounds %struct.bz_stream, ptr %i58, i32 0, i32 6
  %i60 = load i32, ptr %i59, align 4
  %i61 = icmp eq i32 %i60, 0
  br i1 %i61, label %bb62, label %bb68

bb62:                                             ; preds = %bb17
  %i63 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i64 = load ptr, ptr %i63, align 8
  %i65 = getelementptr inbounds %struct.bz_stream, ptr %i64, i32 0, i32 7
  %i66 = load i32, ptr %i65, align 8
  %i67 = add i32 %i66, 1
  store i32 %i67, ptr %i65, align 8
  br label %bb68

bb68:                                             ; preds = %bb62, %bb17
  br label %bb5

bb69:                                             ; preds = %bb12
  %i70 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i71 = load i32, ptr %i70, align 4
  %i72 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i73 = load i32, ptr %i72, align 8
  %i74 = add nsw i32 %i73, 1
  %i75 = icmp eq i32 %i71, %i74
  br i1 %i75, label %bb870, label %bb77

bb77:                                             ; preds = %bb69
  %i78 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i79 = load i32, ptr %i78, align 4
  %i80 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i81 = load i32, ptr %i80, align 8
  %i82 = add nsw i32 %i81, 1
  %i83 = icmp sgt i32 %i79, %i82
  br i1 %i83, label %bb870, label %bb85

bb85:                                             ; preds = %bb77
  %i86 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  store i32 1, ptr %i86, align 8
  %i87 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i88 = load i32, ptr %i87, align 8
  %i89 = trunc i32 %i88 to i8
  %i90 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 2
  store i8 %i89, ptr %i90, align 4
  %i91 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i92 = load i32, ptr %i91, align 4
  %i93 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i94 = load i32, ptr %i93, align 8
  %i95 = mul i32 100000, %i94
  %i96 = icmp uge i32 %i92, %i95
  br i1 %i96, label %bb870, label %bb98

bb98:                                             ; preds = %bb85
  %i99 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i100 = load i32, ptr %i99, align 4
  %i101 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i102 = getelementptr inbounds [257 x i32], ptr %i101, i64 0, i64 0
  %i103 = call i32 @BZ2_indexIntoF(i32 noundef %i100, ptr noundef %i102)
  %i104 = trunc i32 %i103 to i8
  %i105 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i106 = load ptr, ptr %i105, align 8
  %i107 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i108 = load i32, ptr %i107, align 4
  %i109 = zext i32 %i108 to i64
  %i110 = getelementptr inbounds i16, ptr %i106, i64 %i109
  %i111 = load i16, ptr %i110, align 2
  %i112 = zext i16 %i111 to i32
  %i113 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i114 = load ptr, ptr %i113, align 8
  %i115 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i116 = load i32, ptr %i115, align 4
  %i117 = lshr i32 %i116, 1
  %i118 = zext i32 %i117 to i64
  %i119 = getelementptr inbounds i8, ptr %i114, i64 %i118
  %i120 = load i8, ptr %i119, align 1
  %i121 = zext i8 %i120 to i32
  %i122 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i123 = load i32, ptr %i122, align 4
  %i124 = shl i32 %i123, 2
  %i125 = and i32 %i124, 4
  %i126 = lshr i32 %i121, %i125
  %i127 = and i32 %i126, 15
  %i128 = shl i32 %i127, 16
  %i129 = or i32 %i112, %i128
  %i130 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i129, ptr %i130, align 4
  %i131 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i132 = load i32, ptr %i131, align 8
  %i133 = icmp eq i32 %i132, 0
  br i1 %i133, label %bb134, label %bb150

bb134:                                            ; preds = %bb98
  %i135 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i136 = load i32, ptr %i135, align 4
  %i137 = sext i32 %i136 to i64
  %i138 = getelementptr inbounds [512 x i32], ptr @BZ2_rNums, i64 0, i64 %i137
  %i139 = load i32, ptr %i138, align 4
  %i140 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  store i32 %i139, ptr %i140, align 8
  %i141 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i142 = load i32, ptr %i141, align 4
  %i143 = add nsw i32 %i142, 1
  store i32 %i143, ptr %i141, align 4
  %i144 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i145 = load i32, ptr %i144, align 4
  %i146 = icmp eq i32 %i145, 512
  br i1 %i146, label %bb147, label %bb150

bb147:                                            ; preds = %bb134
  %i148 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  store i32 0, ptr %i148, align 4
  br label %bb150

bb150:                                            ; preds = %bb134, %bb147, %bb98
  %i151 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i152 = load i32, ptr %i151, align 8
  %i153 = add nsw i32 %i152, -1
  store i32 %i153, ptr %i151, align 8
  %i154 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i155 = load i32, ptr %i154, align 8
  %i156 = icmp eq i32 %i155, 1
  %i157 = zext i1 %i156 to i64
  %i158 = select i1 %i156, i32 1, i32 0
  %i159 = zext i8 %i104 to i32
  %i160 = xor i32 %i159, %i158
  %i161 = trunc i32 %i160 to i8
  %i162 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i163 = load i32, ptr %i162, align 4
  %i164 = add nsw i32 %i163, 1
  store i32 %i164, ptr %i162, align 4
  %i165 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i166 = load i32, ptr %i165, align 4
  %i167 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i168 = load i32, ptr %i167, align 8
  %i169 = add nsw i32 %i168, 1
  %i170 = icmp eq i32 %i166, %i169
  br i1 %i170, label %bb4, label %bb172

bb172:                                            ; preds = %bb150
  %i173 = zext i8 %i161 to i32
  %i174 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i175 = load i32, ptr %i174, align 8
  %i176 = icmp ne i32 %i173, %i175
  br i1 %i176, label %bb177, label %bb180

bb177:                                            ; preds = %bb172
  %i178 = zext i8 %i161 to i32
  %i179 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %i178, ptr %i179, align 8
  br label %bb4

bb180:                                            ; preds = %bb172
  %i181 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  store i32 2, ptr %i181, align 8
  %i182 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i183 = load i32, ptr %i182, align 4
  %i184 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i185 = load i32, ptr %i184, align 8
  %i186 = mul i32 100000, %i185
  %i187 = icmp uge i32 %i183, %i186
  br i1 %i187, label %bb870, label %bb189

bb189:                                            ; preds = %bb180
  %i190 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i191 = load i32, ptr %i190, align 4
  %i192 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i193 = getelementptr inbounds [257 x i32], ptr %i192, i64 0, i64 0
  %i194 = call i32 @BZ2_indexIntoF(i32 noundef %i191, ptr noundef %i193)
  %i195 = trunc i32 %i194 to i8
  %i196 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i197 = load ptr, ptr %i196, align 8
  %i198 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i199 = load i32, ptr %i198, align 4
  %i200 = zext i32 %i199 to i64
  %i201 = getelementptr inbounds i16, ptr %i197, i64 %i200
  %i202 = load i16, ptr %i201, align 2
  %i203 = zext i16 %i202 to i32
  %i204 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i205 = load ptr, ptr %i204, align 8
  %i206 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i207 = load i32, ptr %i206, align 4
  %i208 = lshr i32 %i207, 1
  %i209 = zext i32 %i208 to i64
  %i210 = getelementptr inbounds i8, ptr %i205, i64 %i209
  %i211 = load i8, ptr %i210, align 1
  %i212 = zext i8 %i211 to i32
  %i213 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i214 = load i32, ptr %i213, align 4
  %i215 = shl i32 %i214, 2
  %i216 = and i32 %i215, 4
  %i217 = lshr i32 %i212, %i216
  %i218 = and i32 %i217, 15
  %i219 = shl i32 %i218, 16
  %i220 = or i32 %i203, %i219
  %i221 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i220, ptr %i221, align 4
  %i222 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i223 = load i32, ptr %i222, align 8
  %i224 = icmp eq i32 %i223, 0
  br i1 %i224, label %bb225, label %bb241

bb225:                                            ; preds = %bb189
  %i226 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i227 = load i32, ptr %i226, align 4
  %i228 = sext i32 %i227 to i64
  %i229 = getelementptr inbounds [512 x i32], ptr @BZ2_rNums, i64 0, i64 %i228
  %i230 = load i32, ptr %i229, align 4
  %i231 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  store i32 %i230, ptr %i231, align 8
  %i232 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i233 = load i32, ptr %i232, align 4
  %i234 = add nsw i32 %i233, 1
  store i32 %i234, ptr %i232, align 4
  %i235 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i236 = load i32, ptr %i235, align 4
  %i237 = icmp eq i32 %i236, 512
  br i1 %i237, label %bb238, label %bb241

bb238:                                            ; preds = %bb225
  %i239 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  store i32 0, ptr %i239, align 4
  br label %bb241

bb241:                                            ; preds = %bb225, %bb238, %bb189
  %i242 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i243 = load i32, ptr %i242, align 8
  %i244 = add nsw i32 %i243, -1
  store i32 %i244, ptr %i242, align 8
  %i245 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i246 = load i32, ptr %i245, align 8
  %i247 = icmp eq i32 %i246, 1
  %i248 = zext i1 %i247 to i64
  %i249 = select i1 %i247, i32 1, i32 0
  %i250 = zext i8 %i195 to i32
  %i251 = xor i32 %i250, %i249
  %i252 = trunc i32 %i251 to i8
  %i253 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i254 = load i32, ptr %i253, align 4
  %i255 = add nsw i32 %i254, 1
  store i32 %i255, ptr %i253, align 4
  %i256 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i257 = load i32, ptr %i256, align 4
  %i258 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i259 = load i32, ptr %i258, align 8
  %i260 = add nsw i32 %i259, 1
  %i261 = icmp eq i32 %i257, %i260
  br i1 %i261, label %bb4, label %bb263

bb263:                                            ; preds = %bb241
  %i264 = zext i8 %i252 to i32
  %i265 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i266 = load i32, ptr %i265, align 8
  %i267 = icmp ne i32 %i264, %i266
  br i1 %i267, label %bb268, label %bb271

bb268:                                            ; preds = %bb263
  %i269 = zext i8 %i252 to i32
  %i270 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %i269, ptr %i270, align 8
  br label %bb4

bb271:                                            ; preds = %bb263
  %i272 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  store i32 3, ptr %i272, align 8
  %i273 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i274 = load i32, ptr %i273, align 4
  %i275 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i276 = load i32, ptr %i275, align 8
  %i277 = mul i32 100000, %i276
  %i278 = icmp uge i32 %i274, %i277
  br i1 %i278, label %bb870, label %bb280

bb280:                                            ; preds = %bb271
  %i281 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i282 = load i32, ptr %i281, align 4
  %i283 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i284 = getelementptr inbounds [257 x i32], ptr %i283, i64 0, i64 0
  %i285 = call i32 @BZ2_indexIntoF(i32 noundef %i282, ptr noundef %i284)
  %i286 = trunc i32 %i285 to i8
  %i287 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i288 = load ptr, ptr %i287, align 8
  %i289 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i290 = load i32, ptr %i289, align 4
  %i291 = zext i32 %i290 to i64
  %i292 = getelementptr inbounds i16, ptr %i288, i64 %i291
  %i293 = load i16, ptr %i292, align 2
  %i294 = zext i16 %i293 to i32
  %i295 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i296 = load ptr, ptr %i295, align 8
  %i297 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i298 = load i32, ptr %i297, align 4
  %i299 = lshr i32 %i298, 1
  %i300 = zext i32 %i299 to i64
  %i301 = getelementptr inbounds i8, ptr %i296, i64 %i300
  %i302 = load i8, ptr %i301, align 1
  %i303 = zext i8 %i302 to i32
  %i304 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i305 = load i32, ptr %i304, align 4
  %i306 = shl i32 %i305, 2
  %i307 = and i32 %i306, 4
  %i308 = lshr i32 %i303, %i307
  %i309 = and i32 %i308, 15
  %i310 = shl i32 %i309, 16
  %i311 = or i32 %i294, %i310
  %i312 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i311, ptr %i312, align 4
  %i313 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i314 = load i32, ptr %i313, align 8
  %i315 = icmp eq i32 %i314, 0
  br i1 %i315, label %bb316, label %bb332

bb316:                                            ; preds = %bb280
  %i317 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i318 = load i32, ptr %i317, align 4
  %i319 = sext i32 %i318 to i64
  %i320 = getelementptr inbounds [512 x i32], ptr @BZ2_rNums, i64 0, i64 %i319
  %i321 = load i32, ptr %i320, align 4
  %i322 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  store i32 %i321, ptr %i322, align 8
  %i323 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i324 = load i32, ptr %i323, align 4
  %i325 = add nsw i32 %i324, 1
  store i32 %i325, ptr %i323, align 4
  %i326 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i327 = load i32, ptr %i326, align 4
  %i328 = icmp eq i32 %i327, 512
  br i1 %i328, label %bb329, label %bb332

bb329:                                            ; preds = %bb316
  %i330 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  store i32 0, ptr %i330, align 4
  br label %bb332

bb332:                                            ; preds = %bb316, %bb329, %bb280
  %i333 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i334 = load i32, ptr %i333, align 8
  %i335 = add nsw i32 %i334, -1
  store i32 %i335, ptr %i333, align 8
  %i336 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i337 = load i32, ptr %i336, align 8
  %i338 = icmp eq i32 %i337, 1
  %i339 = zext i1 %i338 to i64
  %i340 = select i1 %i338, i32 1, i32 0
  %i341 = zext i8 %i286 to i32
  %i342 = xor i32 %i341, %i340
  %i343 = trunc i32 %i342 to i8
  %i344 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i345 = load i32, ptr %i344, align 4
  %i346 = add nsw i32 %i345, 1
  store i32 %i346, ptr %i344, align 4
  %i347 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i348 = load i32, ptr %i347, align 4
  %i349 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i350 = load i32, ptr %i349, align 8
  %i351 = add nsw i32 %i350, 1
  %i352 = icmp eq i32 %i348, %i351
  br i1 %i352, label %bb4, label %bb354

bb354:                                            ; preds = %bb332
  %i355 = zext i8 %i343 to i32
  %i356 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i357 = load i32, ptr %i356, align 8
  %i358 = icmp ne i32 %i355, %i357
  br i1 %i358, label %bb359, label %bb362

bb359:                                            ; preds = %bb354
  %i360 = zext i8 %i343 to i32
  %i361 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %i360, ptr %i361, align 8
  br label %bb4

bb362:                                            ; preds = %bb354
  %i363 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i364 = load i32, ptr %i363, align 4
  %i365 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i366 = load i32, ptr %i365, align 8
  %i367 = mul i32 100000, %i366
  %i368 = icmp uge i32 %i364, %i367
  br i1 %i368, label %bb870, label %bb370

bb370:                                            ; preds = %bb362
  %i371 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i372 = load i32, ptr %i371, align 4
  %i373 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i374 = getelementptr inbounds [257 x i32], ptr %i373, i64 0, i64 0
  %i375 = call i32 @BZ2_indexIntoF(i32 noundef %i372, ptr noundef %i374)
  %i376 = trunc i32 %i375 to i8
  %i377 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i378 = load ptr, ptr %i377, align 8
  %i379 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i380 = load i32, ptr %i379, align 4
  %i381 = zext i32 %i380 to i64
  %i382 = getelementptr inbounds i16, ptr %i378, i64 %i381
  %i383 = load i16, ptr %i382, align 2
  %i384 = zext i16 %i383 to i32
  %i385 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i386 = load ptr, ptr %i385, align 8
  %i387 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i388 = load i32, ptr %i387, align 4
  %i389 = lshr i32 %i388, 1
  %i390 = zext i32 %i389 to i64
  %i391 = getelementptr inbounds i8, ptr %i386, i64 %i390
  %i392 = load i8, ptr %i391, align 1
  %i393 = zext i8 %i392 to i32
  %i394 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i395 = load i32, ptr %i394, align 4
  %i396 = shl i32 %i395, 2
  %i397 = and i32 %i396, 4
  %i398 = lshr i32 %i393, %i397
  %i399 = and i32 %i398, 15
  %i400 = shl i32 %i399, 16
  %i401 = or i32 %i384, %i400
  %i402 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i401, ptr %i402, align 4
  %i403 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i404 = load i32, ptr %i403, align 8
  %i405 = icmp eq i32 %i404, 0
  br i1 %i405, label %bb406, label %bb422

bb406:                                            ; preds = %bb370
  %i407 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i408 = load i32, ptr %i407, align 4
  %i409 = sext i32 %i408 to i64
  %i410 = getelementptr inbounds [512 x i32], ptr @BZ2_rNums, i64 0, i64 %i409
  %i411 = load i32, ptr %i410, align 4
  %i412 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  store i32 %i411, ptr %i412, align 8
  %i413 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i414 = load i32, ptr %i413, align 4
  %i415 = add nsw i32 %i414, 1
  store i32 %i415, ptr %i413, align 4
  %i416 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i417 = load i32, ptr %i416, align 4
  %i418 = icmp eq i32 %i417, 512
  br i1 %i418, label %bb419, label %bb422

bb419:                                            ; preds = %bb406
  %i420 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  store i32 0, ptr %i420, align 4
  br label %bb422

bb422:                                            ; preds = %bb406, %bb419, %bb370
  %i423 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i424 = load i32, ptr %i423, align 8
  %i425 = add nsw i32 %i424, -1
  store i32 %i425, ptr %i423, align 8
  %i426 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i427 = load i32, ptr %i426, align 8
  %i428 = icmp eq i32 %i427, 1
  %i429 = zext i1 %i428 to i64
  %i430 = select i1 %i428, i32 1, i32 0
  %i431 = zext i8 %i376 to i32
  %i432 = xor i32 %i431, %i430
  %i433 = trunc i32 %i432 to i8
  %i434 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i435 = load i32, ptr %i434, align 4
  %i436 = add nsw i32 %i435, 1
  store i32 %i436, ptr %i434, align 4
  %i437 = zext i8 %i433 to i32
  %i438 = add nsw i32 %i437, 4
  %i439 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  store i32 %i438, ptr %i439, align 8
  %i440 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i441 = load i32, ptr %i440, align 4
  %i442 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i443 = load i32, ptr %i442, align 8
  %i444 = mul i32 100000, %i443
  %i445 = icmp uge i32 %i441, %i444
  br i1 %i445, label %bb870, label %bb447

bb447:                                            ; preds = %bb422
  %i448 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i449 = load i32, ptr %i448, align 4
  %i450 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i451 = getelementptr inbounds [257 x i32], ptr %i450, i64 0, i64 0
  %i452 = call i32 @BZ2_indexIntoF(i32 noundef %i449, ptr noundef %i451)
  %i453 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %i452, ptr %i453, align 8
  %i454 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i455 = load ptr, ptr %i454, align 8
  %i456 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i457 = load i32, ptr %i456, align 4
  %i458 = zext i32 %i457 to i64
  %i459 = getelementptr inbounds i16, ptr %i455, i64 %i458
  %i460 = load i16, ptr %i459, align 2
  %i461 = zext i16 %i460 to i32
  %i462 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i463 = load ptr, ptr %i462, align 8
  %i464 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i465 = load i32, ptr %i464, align 4
  %i466 = lshr i32 %i465, 1
  %i467 = zext i32 %i466 to i64
  %i468 = getelementptr inbounds i8, ptr %i463, i64 %i467
  %i469 = load i8, ptr %i468, align 1
  %i470 = zext i8 %i469 to i32
  %i471 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i472 = load i32, ptr %i471, align 4
  %i473 = shl i32 %i472, 2
  %i474 = and i32 %i473, 4
  %i475 = lshr i32 %i470, %i474
  %i476 = and i32 %i475, 15
  %i477 = shl i32 %i476, 16
  %i478 = or i32 %i461, %i477
  %i479 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i478, ptr %i479, align 4
  %i480 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i481 = load i32, ptr %i480, align 8
  %i482 = icmp eq i32 %i481, 0
  br i1 %i482, label %bb483, label %bb499

bb483:                                            ; preds = %bb447
  %i484 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i485 = load i32, ptr %i484, align 4
  %i486 = sext i32 %i485 to i64
  %i487 = getelementptr inbounds [512 x i32], ptr @BZ2_rNums, i64 0, i64 %i486
  %i488 = load i32, ptr %i487, align 4
  %i489 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  store i32 %i488, ptr %i489, align 8
  %i490 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i491 = load i32, ptr %i490, align 4
  %i492 = add nsw i32 %i491, 1
  store i32 %i492, ptr %i490, align 4
  %i493 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i494 = load i32, ptr %i493, align 4
  %i495 = icmp eq i32 %i494, 512
  br i1 %i495, label %bb496, label %bb499

bb496:                                            ; preds = %bb483
  %i497 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  store i32 0, ptr %i497, align 4
  br label %bb499

bb499:                                            ; preds = %bb483, %bb496, %bb447
  %i500 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i501 = load i32, ptr %i500, align 8
  %i502 = add nsw i32 %i501, -1
  store i32 %i502, ptr %i500, align 8
  %i503 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i504 = load i32, ptr %i503, align 8
  %i505 = icmp eq i32 %i504, 1
  %i506 = zext i1 %i505 to i64
  %i507 = select i1 %i505, i32 1, i32 0
  %i508 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i509 = load i32, ptr %i508, align 8
  %i510 = xor i32 %i509, %i507
  store i32 %i510, ptr %i508, align 8
  %i511 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i512 = load i32, ptr %i511, align 4
  %i513 = add nsw i32 %i512, 1
  store i32 %i513, ptr %i511, align 4
  br label %bb4

bb515:                                            ; preds = %bb729, %bb669, %bb609, %bb, %bb834, %bb777, %bb717, %bb657
  br label %bb516

bb516:                                            ; preds = %bb579, %bb515
  %i517 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i518 = load ptr, ptr %i517, align 8
  %i519 = getelementptr inbounds %struct.bz_stream, ptr %i518, i32 0, i32 5
  %i520 = load i32, ptr %i519, align 8
  %i521 = icmp eq i32 %i520, 0
  br i1 %i521, label %bb870, label %bb523

bb523:                                            ; preds = %bb516
  %i524 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  %i525 = load i32, ptr %i524, align 8
  %i526 = icmp eq i32 %i525, 0
  br i1 %i526, label %bb580, label %bb528

bb528:                                            ; preds = %bb523
  %i529 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 2
  %i530 = load i8, ptr %i529, align 4
  %i531 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i532 = load ptr, ptr %i531, align 8
  %i533 = getelementptr inbounds %struct.bz_stream, ptr %i532, i32 0, i32 4
  %i534 = load ptr, ptr %i533, align 8
  store i8 %i530, ptr %i534, align 1
  %i535 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 25
  %i536 = load i32, ptr %i535, align 8
  %i537 = shl i32 %i536, 8
  %i538 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 25
  %i539 = load i32, ptr %i538, align 8
  %i540 = lshr i32 %i539, 24
  %i541 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 2
  %i542 = load i8, ptr %i541, align 4
  %i543 = zext i8 %i542 to i32
  %i544 = xor i32 %i540, %i543
  %i545 = zext i32 %i544 to i64
  %i546 = getelementptr inbounds [256 x i32], ptr @BZ2_crc32Table, i64 0, i64 %i545
  %i547 = load i32, ptr %i546, align 4
  %i548 = xor i32 %i537, %i547
  %i549 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 25
  store i32 %i548, ptr %i549, align 8
  %i550 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  %i551 = load i32, ptr %i550, align 8
  %i552 = add nsw i32 %i551, -1
  store i32 %i552, ptr %i550, align 8
  %i553 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i554 = load ptr, ptr %i553, align 8
  %i555 = getelementptr inbounds %struct.bz_stream, ptr %i554, i32 0, i32 4
  %i556 = load ptr, ptr %i555, align 8
  %i557 = getelementptr inbounds i8, ptr %i556, i32 1
  store ptr %i557, ptr %i555, align 8
  %i558 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i559 = load ptr, ptr %i558, align 8
  %i560 = getelementptr inbounds %struct.bz_stream, ptr %i559, i32 0, i32 5
  %i561 = load i32, ptr %i560, align 8
  %i562 = add i32 %i561, -1
  store i32 %i562, ptr %i560, align 8
  %i563 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i564 = load ptr, ptr %i563, align 8
  %i565 = getelementptr inbounds %struct.bz_stream, ptr %i564, i32 0, i32 6
  %i566 = load i32, ptr %i565, align 4
  %i567 = add i32 %i566, 1
  store i32 %i567, ptr %i565, align 4
  %i568 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i569 = load ptr, ptr %i568, align 8
  %i570 = getelementptr inbounds %struct.bz_stream, ptr %i569, i32 0, i32 6
  %i571 = load i32, ptr %i570, align 4
  %i572 = icmp eq i32 %i571, 0
  br i1 %i572, label %bb573, label %bb579

bb573:                                            ; preds = %bb528
  %i574 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i575 = load ptr, ptr %i574, align 8
  %i576 = getelementptr inbounds %struct.bz_stream, ptr %i575, i32 0, i32 7
  %i577 = load i32, ptr %i576, align 8
  %i578 = add i32 %i577, 1
  store i32 %i578, ptr %i576, align 8
  br label %bb579

bb579:                                            ; preds = %bb573, %bb528
  br label %bb516

bb580:                                            ; preds = %bb523
  %i581 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i582 = load i32, ptr %i581, align 4
  %i583 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i584 = load i32, ptr %i583, align 8
  %i585 = add nsw i32 %i584, 1
  %i586 = icmp eq i32 %i582, %i585
  br i1 %i586, label %bb870, label %bb588

bb588:                                            ; preds = %bb580
  %i589 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i590 = load i32, ptr %i589, align 4
  %i591 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i592 = load i32, ptr %i591, align 8
  %i593 = add nsw i32 %i592, 1
  %i594 = icmp sgt i32 %i590, %i593
  br i1 %i594, label %bb870, label %bb596

bb596:                                            ; preds = %bb588
  %i597 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  store i32 1, ptr %i597, align 8
  %i598 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i599 = load i32, ptr %i598, align 8
  %i600 = trunc i32 %i599 to i8
  %i601 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 2
  store i8 %i600, ptr %i601, align 4
  %i602 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i603 = load i32, ptr %i602, align 4
  %i604 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i605 = load i32, ptr %i604, align 8
  %i606 = mul i32 100000, %i605
  %i607 = icmp uge i32 %i603, %i606
  br i1 %i607, label %bb870, label %bb609

bb609:                                            ; preds = %bb596
  %i610 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i611 = load i32, ptr %i610, align 4
  %i612 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i613 = getelementptr inbounds [257 x i32], ptr %i612, i64 0, i64 0
  %i614 = call i32 @BZ2_indexIntoF(i32 noundef %i611, ptr noundef %i613)
  %i615 = trunc i32 %i614 to i8
  %i616 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i617 = load ptr, ptr %i616, align 8
  %i618 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i619 = load i32, ptr %i618, align 4
  %i620 = zext i32 %i619 to i64
  %i621 = getelementptr inbounds i16, ptr %i617, i64 %i620
  %i622 = load i16, ptr %i621, align 2
  %i623 = zext i16 %i622 to i32
  %i624 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i625 = load ptr, ptr %i624, align 8
  %i626 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i627 = load i32, ptr %i626, align 4
  %i628 = lshr i32 %i627, 1
  %i629 = zext i32 %i628 to i64
  %i630 = getelementptr inbounds i8, ptr %i625, i64 %i629
  %i631 = load i8, ptr %i630, align 1
  %i632 = zext i8 %i631 to i32
  %i633 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i634 = load i32, ptr %i633, align 4
  %i635 = shl i32 %i634, 2
  %i636 = and i32 %i635, 4
  %i637 = lshr i32 %i632, %i636
  %i638 = and i32 %i637, 15
  %i639 = shl i32 %i638, 16
  %i640 = or i32 %i623, %i639
  %i641 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i640, ptr %i641, align 4
  %i642 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i643 = load i32, ptr %i642, align 4
  %i644 = add nsw i32 %i643, 1
  store i32 %i644, ptr %i642, align 4
  %i645 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i646 = load i32, ptr %i645, align 4
  %i647 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i648 = load i32, ptr %i647, align 8
  %i649 = add nsw i32 %i648, 1
  %i650 = icmp eq i32 %i646, %i649
  br i1 %i650, label %bb515, label %bb652

bb652:                                            ; preds = %bb609
  %i653 = zext i8 %i615 to i32
  %i654 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i655 = load i32, ptr %i654, align 8
  %i656 = icmp ne i32 %i653, %i655
  br i1 %i656, label %bb657, label %bb660

bb657:                                            ; preds = %bb652
  %i658 = zext i8 %i615 to i32
  %i659 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %i658, ptr %i659, align 8
  br label %bb515

bb660:                                            ; preds = %bb652
  %i661 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  store i32 2, ptr %i661, align 8
  %i662 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i663 = load i32, ptr %i662, align 4
  %i664 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i665 = load i32, ptr %i664, align 8
  %i666 = mul i32 100000, %i665
  %i667 = icmp uge i32 %i663, %i666
  br i1 %i667, label %bb870, label %bb669

bb669:                                            ; preds = %bb660
  %i670 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i671 = load i32, ptr %i670, align 4
  %i672 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i673 = getelementptr inbounds [257 x i32], ptr %i672, i64 0, i64 0
  %i674 = call i32 @BZ2_indexIntoF(i32 noundef %i671, ptr noundef %i673)
  %i675 = trunc i32 %i674 to i8
  %i676 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i677 = load ptr, ptr %i676, align 8
  %i678 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i679 = load i32, ptr %i678, align 4
  %i680 = zext i32 %i679 to i64
  %i681 = getelementptr inbounds i16, ptr %i677, i64 %i680
  %i682 = load i16, ptr %i681, align 2
  %i683 = zext i16 %i682 to i32
  %i684 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i685 = load ptr, ptr %i684, align 8
  %i686 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i687 = load i32, ptr %i686, align 4
  %i688 = lshr i32 %i687, 1
  %i689 = zext i32 %i688 to i64
  %i690 = getelementptr inbounds i8, ptr %i685, i64 %i689
  %i691 = load i8, ptr %i690, align 1
  %i692 = zext i8 %i691 to i32
  %i693 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i694 = load i32, ptr %i693, align 4
  %i695 = shl i32 %i694, 2
  %i696 = and i32 %i695, 4
  %i697 = lshr i32 %i692, %i696
  %i698 = and i32 %i697, 15
  %i699 = shl i32 %i698, 16
  %i700 = or i32 %i683, %i699
  %i701 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i700, ptr %i701, align 4
  %i702 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i703 = load i32, ptr %i702, align 4
  %i704 = add nsw i32 %i703, 1
  store i32 %i704, ptr %i702, align 4
  %i705 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i706 = load i32, ptr %i705, align 4
  %i707 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i708 = load i32, ptr %i707, align 8
  %i709 = add nsw i32 %i708, 1
  %i710 = icmp eq i32 %i706, %i709
  br i1 %i710, label %bb515, label %bb712

bb712:                                            ; preds = %bb669
  %i713 = zext i8 %i675 to i32
  %i714 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i715 = load i32, ptr %i714, align 8
  %i716 = icmp ne i32 %i713, %i715
  br i1 %i716, label %bb717, label %bb720

bb717:                                            ; preds = %bb712
  %i718 = zext i8 %i675 to i32
  %i719 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %i718, ptr %i719, align 8
  br label %bb515

bb720:                                            ; preds = %bb712
  %i721 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  store i32 3, ptr %i721, align 8
  %i722 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i723 = load i32, ptr %i722, align 4
  %i724 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i725 = load i32, ptr %i724, align 8
  %i726 = mul i32 100000, %i725
  %i727 = icmp uge i32 %i723, %i726
  br i1 %i727, label %bb870, label %bb729

bb729:                                            ; preds = %bb720
  %i730 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i731 = load i32, ptr %i730, align 4
  %i732 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i733 = getelementptr inbounds [257 x i32], ptr %i732, i64 0, i64 0
  %i734 = call i32 @BZ2_indexIntoF(i32 noundef %i731, ptr noundef %i733)
  %i735 = trunc i32 %i734 to i8
  %i736 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i737 = load ptr, ptr %i736, align 8
  %i738 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i739 = load i32, ptr %i738, align 4
  %i740 = zext i32 %i739 to i64
  %i741 = getelementptr inbounds i16, ptr %i737, i64 %i740
  %i742 = load i16, ptr %i741, align 2
  %i743 = zext i16 %i742 to i32
  %i744 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i745 = load ptr, ptr %i744, align 8
  %i746 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i747 = load i32, ptr %i746, align 4
  %i748 = lshr i32 %i747, 1
  %i749 = zext i32 %i748 to i64
  %i750 = getelementptr inbounds i8, ptr %i745, i64 %i749
  %i751 = load i8, ptr %i750, align 1
  %i752 = zext i8 %i751 to i32
  %i753 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i754 = load i32, ptr %i753, align 4
  %i755 = shl i32 %i754, 2
  %i756 = and i32 %i755, 4
  %i757 = lshr i32 %i752, %i756
  %i758 = and i32 %i757, 15
  %i759 = shl i32 %i758, 16
  %i760 = or i32 %i743, %i759
  %i761 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i760, ptr %i761, align 4
  %i762 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i763 = load i32, ptr %i762, align 4
  %i764 = add nsw i32 %i763, 1
  store i32 %i764, ptr %i762, align 4
  %i765 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i766 = load i32, ptr %i765, align 4
  %i767 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i768 = load i32, ptr %i767, align 8
  %i769 = add nsw i32 %i768, 1
  %i770 = icmp eq i32 %i766, %i769
  br i1 %i770, label %bb515, label %bb772

bb772:                                            ; preds = %bb729
  %i773 = zext i8 %i735 to i32
  %i774 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i775 = load i32, ptr %i774, align 8
  %i776 = icmp ne i32 %i773, %i775
  br i1 %i776, label %bb777, label %bb780

bb777:                                            ; preds = %bb772
  %i778 = zext i8 %i735 to i32
  %i779 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %i778, ptr %i779, align 8
  br label %bb515

bb780:                                            ; preds = %bb772
  %i781 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i782 = load i32, ptr %i781, align 4
  %i783 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i784 = load i32, ptr %i783, align 8
  %i785 = mul i32 100000, %i784
  %i786 = icmp uge i32 %i782, %i785
  br i1 %i786, label %bb870, label %bb788

bb788:                                            ; preds = %bb780
  %i789 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i790 = load i32, ptr %i789, align 4
  %i791 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i792 = getelementptr inbounds [257 x i32], ptr %i791, i64 0, i64 0
  %i793 = call i32 @BZ2_indexIntoF(i32 noundef %i790, ptr noundef %i792)
  %i794 = trunc i32 %i793 to i8
  %i795 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i796 = load ptr, ptr %i795, align 8
  %i797 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i798 = load i32, ptr %i797, align 4
  %i799 = zext i32 %i798 to i64
  %i800 = getelementptr inbounds i16, ptr %i796, i64 %i799
  %i801 = load i16, ptr %i800, align 2
  %i802 = zext i16 %i801 to i32
  %i803 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i804 = load ptr, ptr %i803, align 8
  %i805 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i806 = load i32, ptr %i805, align 4
  %i807 = lshr i32 %i806, 1
  %i808 = zext i32 %i807 to i64
  %i809 = getelementptr inbounds i8, ptr %i804, i64 %i808
  %i810 = load i8, ptr %i809, align 1
  %i811 = zext i8 %i810 to i32
  %i812 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i813 = load i32, ptr %i812, align 4
  %i814 = shl i32 %i813, 2
  %i815 = and i32 %i814, 4
  %i816 = lshr i32 %i811, %i815
  %i817 = and i32 %i816, 15
  %i818 = shl i32 %i817, 16
  %i819 = or i32 %i802, %i818
  %i820 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i819, ptr %i820, align 4
  %i821 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i822 = load i32, ptr %i821, align 4
  %i823 = add nsw i32 %i822, 1
  store i32 %i823, ptr %i821, align 4
  %i824 = zext i8 %i794 to i32
  %i825 = add nsw i32 %i824, 4
  %i826 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  store i32 %i825, ptr %i826, align 8
  %i827 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i828 = load i32, ptr %i827, align 4
  %i829 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i830 = load i32, ptr %i829, align 8
  %i831 = mul i32 100000, %i830
  %i832 = icmp uge i32 %i828, %i831
  br i1 %i832, label %bb870, label %bb834

bb834:                                            ; preds = %bb788
  %i835 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i836 = load i32, ptr %i835, align 4
  %i837 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i838 = getelementptr inbounds [257 x i32], ptr %i837, i64 0, i64 0
  %i839 = call i32 @BZ2_indexIntoF(i32 noundef %i836, ptr noundef %i838)
  %i840 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %i839, ptr %i840, align 8
  %i841 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i842 = load ptr, ptr %i841, align 8
  %i843 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i844 = load i32, ptr %i843, align 4
  %i845 = zext i32 %i844 to i64
  %i846 = getelementptr inbounds i16, ptr %i842, i64 %i845
  %i847 = load i16, ptr %i846, align 2
  %i848 = zext i16 %i847 to i32
  %i849 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i850 = load ptr, ptr %i849, align 8
  %i851 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i852 = load i32, ptr %i851, align 4
  %i853 = lshr i32 %i852, 1
  %i854 = zext i32 %i853 to i64
  %i855 = getelementptr inbounds i8, ptr %i850, i64 %i854
  %i856 = load i8, ptr %i855, align 1
  %i857 = zext i8 %i856 to i32
  %i858 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i859 = load i32, ptr %i858, align 4
  %i860 = shl i32 %i859, 2
  %i861 = and i32 %i860, 4
  %i862 = lshr i32 %i857, %i861
  %i863 = and i32 %i862, 15
  %i864 = shl i32 %i863, 16
  %i865 = or i32 %i848, %i864
  %i866 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i865, ptr %i866, align 4
  %i867 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i868 = load i32, ptr %i867, align 4
  %i869 = add nsw i32 %i868, 1
  store i32 %i869, ptr %i867, align 4
  br label %bb515

bb870:                                            ; preds = %bb788, %bb780, %bb720, %bb660, %bb596, %bb588, %bb580, %bb516, %bb422, %bb362, %bb271, %bb180, %bb85, %bb77, %bb69, %bb5
  %.0 = phi i8 [ 0, %bb5 ], [ 0, %bb69 ], [ 1, %bb77 ], [ 1, %bb85 ], [ 1, %bb180 ], [ 1, %bb271 ], [ 1, %bb362 ], [ 1, %bb422 ], [ 0, %bb516 ], [ 0, %bb580 ], [ 1, %bb588 ], [ 1, %bb596 ], [ 1, %bb660 ], [ 1, %bb720 ], [ 1, %bb780 ], [ 1, %bb788 ]
  ret i8 %.0
}

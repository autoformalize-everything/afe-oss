; unRLE_obuf_to_output_FAST (bzlib.c:535-682), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.DState = type { ptr, i32, i8, i32, i8, i32, i32, i32, i32, i32, i8, i32, i32, i32, i32, i32, [256 x i32], i32, [257 x i32], [257 x i32], ptr, ptr, ptr, i32, i32, i32, i32, i32, [256 x i8], [16 x i8], [256 x i8], [4096 x i8], [16 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [6 x [258 x i32]], [6 x i32], i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, ptr, ptr, ptr }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }

@BZ2_crc32Table = external global [256 x i32], align 16
@BZ2_rNums = external global [512 x i32], align 16

define internal zeroext i8 @unRLE_obuf_to_output_FAST(ptr noundef %arg) #0 {
bb:
  %i = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 4
  %i31 = load i8, ptr %i, align 4
  %i32 = icmp ne i8 %i31, 0
  br i1 %i32, label %bb34, label %bb461

bb34:                                             ; preds = %bb311, %bb237, %bb163, %bb, %bb446, %bb338, %bb264, %bb190
  br label %bb35

bb35:                                             ; preds = %bb98, %bb34
  %i36 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i37 = load ptr, ptr %i36, align 8
  %i38 = getelementptr inbounds %struct.bz_stream, ptr %i37, i32 0, i32 5
  %i39 = load i32, ptr %i38, align 8
  %i40 = icmp eq i32 %i39, 0
  br i1 %i40, label %bb652, label %bb42

bb42:                                             ; preds = %bb35
  %i43 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  %i44 = load i32, ptr %i43, align 8
  %i45 = icmp eq i32 %i44, 0
  br i1 %i45, label %bb99, label %bb47

bb47:                                             ; preds = %bb42
  %i48 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 2
  %i49 = load i8, ptr %i48, align 4
  %i50 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i51 = load ptr, ptr %i50, align 8
  %i52 = getelementptr inbounds %struct.bz_stream, ptr %i51, i32 0, i32 4
  %i53 = load ptr, ptr %i52, align 8
  store i8 %i49, ptr %i53, align 1
  %i54 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 25
  %i55 = load i32, ptr %i54, align 8
  %i56 = shl i32 %i55, 8
  %i57 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 25
  %i58 = load i32, ptr %i57, align 8
  %i59 = lshr i32 %i58, 24
  %i60 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 2
  %i61 = load i8, ptr %i60, align 4
  %i62 = zext i8 %i61 to i32
  %i63 = xor i32 %i59, %i62
  %i64 = zext i32 %i63 to i64
  %i65 = getelementptr inbounds [256 x i32], ptr @BZ2_crc32Table, i64 0, i64 %i64
  %i66 = load i32, ptr %i65, align 4
  %i67 = xor i32 %i56, %i66
  %i68 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 25
  store i32 %i67, ptr %i68, align 8
  %i69 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  %i70 = load i32, ptr %i69, align 8
  %i71 = add nsw i32 %i70, -1
  store i32 %i71, ptr %i69, align 8
  %i72 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i73 = load ptr, ptr %i72, align 8
  %i74 = getelementptr inbounds %struct.bz_stream, ptr %i73, i32 0, i32 4
  %i75 = load ptr, ptr %i74, align 8
  %i76 = getelementptr inbounds i8, ptr %i75, i32 1
  store ptr %i76, ptr %i74, align 8
  %i77 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i78 = load ptr, ptr %i77, align 8
  %i79 = getelementptr inbounds %struct.bz_stream, ptr %i78, i32 0, i32 5
  %i80 = load i32, ptr %i79, align 8
  %i81 = add i32 %i80, -1
  store i32 %i81, ptr %i79, align 8
  %i82 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i83 = load ptr, ptr %i82, align 8
  %i84 = getelementptr inbounds %struct.bz_stream, ptr %i83, i32 0, i32 6
  %i85 = load i32, ptr %i84, align 4
  %i86 = add i32 %i85, 1
  store i32 %i86, ptr %i84, align 4
  %i87 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i88 = load ptr, ptr %i87, align 8
  %i89 = getelementptr inbounds %struct.bz_stream, ptr %i88, i32 0, i32 6
  %i90 = load i32, ptr %i89, align 4
  %i91 = icmp eq i32 %i90, 0
  br i1 %i91, label %bb92, label %bb98

bb92:                                             ; preds = %bb47
  %i93 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i94 = load ptr, ptr %i93, align 8
  %i95 = getelementptr inbounds %struct.bz_stream, ptr %i94, i32 0, i32 7
  %i96 = load i32, ptr %i95, align 8
  %i97 = add i32 %i96, 1
  store i32 %i97, ptr %i95, align 8
  br label %bb98

bb98:                                             ; preds = %bb92, %bb47
  br label %bb35

bb99:                                             ; preds = %bb42
  %i100 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i101 = load i32, ptr %i100, align 4
  %i102 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i103 = load i32, ptr %i102, align 8
  %i104 = add nsw i32 %i103, 1
  %i105 = icmp eq i32 %i101, %i104
  br i1 %i105, label %bb652, label %bb107

bb107:                                            ; preds = %bb99
  %i108 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i109 = load i32, ptr %i108, align 4
  %i110 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i111 = load i32, ptr %i110, align 8
  %i112 = add nsw i32 %i111, 1
  %i113 = icmp sgt i32 %i109, %i112
  br i1 %i113, label %bb652, label %bb115

bb115:                                            ; preds = %bb107
  %i116 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  store i32 1, ptr %i116, align 8
  %i117 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i118 = load i32, ptr %i117, align 8
  %i119 = trunc i32 %i118 to i8
  %i120 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 2
  store i8 %i119, ptr %i120, align 4
  %i121 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i122 = load i32, ptr %i121, align 4
  %i123 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i124 = load i32, ptr %i123, align 8
  %i125 = mul i32 100000, %i124
  %i126 = icmp uge i32 %i122, %i125
  br i1 %i126, label %bb652, label %bb128

bb128:                                            ; preds = %bb115
  %i129 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 20
  %i130 = load ptr, ptr %i129, align 8
  %i131 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i132 = load i32, ptr %i131, align 4
  %i133 = zext i32 %i132 to i64
  %i134 = getelementptr inbounds i32, ptr %i130, i64 %i133
  %i135 = load i32, ptr %i134, align 4
  %i136 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i135, ptr %i136, align 4
  %i137 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i138 = load i32, ptr %i137, align 4
  %i139 = and i32 %i138, 255
  %i140 = trunc i32 %i139 to i8
  %i141 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i142 = load i32, ptr %i141, align 4
  %i143 = lshr i32 %i142, 8
  store i32 %i143, ptr %i141, align 4
  %i144 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i145 = load i32, ptr %i144, align 8
  %i146 = icmp eq i32 %i145, 0
  br i1 %i146, label %bb147, label %bb163

bb147:                                            ; preds = %bb128
  %i148 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i149 = load i32, ptr %i148, align 4
  %i150 = sext i32 %i149 to i64
  %i151 = getelementptr inbounds [512 x i32], ptr @BZ2_rNums, i64 0, i64 %i150
  %i152 = load i32, ptr %i151, align 4
  %i153 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  store i32 %i152, ptr %i153, align 8
  %i154 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i155 = load i32, ptr %i154, align 4
  %i156 = add nsw i32 %i155, 1
  store i32 %i156, ptr %i154, align 4
  %i157 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i158 = load i32, ptr %i157, align 4
  %i159 = icmp eq i32 %i158, 512
  br i1 %i159, label %bb160, label %bb163

bb160:                                            ; preds = %bb147
  %i161 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  store i32 0, ptr %i161, align 4
  br label %bb163

bb163:                                            ; preds = %bb147, %bb160, %bb128
  %i164 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i165 = load i32, ptr %i164, align 8
  %i166 = add nsw i32 %i165, -1
  store i32 %i166, ptr %i164, align 8
  %i167 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i168 = load i32, ptr %i167, align 8
  %i169 = icmp eq i32 %i168, 1
  %i170 = zext i1 %i169 to i64
  %i171 = select i1 %i169, i32 1, i32 0
  %i172 = zext i8 %i140 to i32
  %i173 = xor i32 %i172, %i171
  %i174 = trunc i32 %i173 to i8
  %i175 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i176 = load i32, ptr %i175, align 4
  %i177 = add nsw i32 %i176, 1
  store i32 %i177, ptr %i175, align 4
  %i178 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i179 = load i32, ptr %i178, align 4
  %i180 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i181 = load i32, ptr %i180, align 8
  %i182 = add nsw i32 %i181, 1
  %i183 = icmp eq i32 %i179, %i182
  br i1 %i183, label %bb34, label %bb185

bb185:                                            ; preds = %bb163
  %i186 = zext i8 %i174 to i32
  %i187 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i188 = load i32, ptr %i187, align 8
  %i189 = icmp ne i32 %i186, %i188
  br i1 %i189, label %bb190, label %bb193

bb190:                                            ; preds = %bb185
  %i191 = zext i8 %i174 to i32
  %i192 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %i191, ptr %i192, align 8
  br label %bb34

bb193:                                            ; preds = %bb185
  %i194 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  store i32 2, ptr %i194, align 8
  %i195 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i196 = load i32, ptr %i195, align 4
  %i197 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i198 = load i32, ptr %i197, align 8
  %i199 = mul i32 100000, %i198
  %i200 = icmp uge i32 %i196, %i199
  br i1 %i200, label %bb652, label %bb202

bb202:                                            ; preds = %bb193
  %i203 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 20
  %i204 = load ptr, ptr %i203, align 8
  %i205 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i206 = load i32, ptr %i205, align 4
  %i207 = zext i32 %i206 to i64
  %i208 = getelementptr inbounds i32, ptr %i204, i64 %i207
  %i209 = load i32, ptr %i208, align 4
  %i210 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i209, ptr %i210, align 4
  %i211 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i212 = load i32, ptr %i211, align 4
  %i213 = and i32 %i212, 255
  %i214 = trunc i32 %i213 to i8
  %i215 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i216 = load i32, ptr %i215, align 4
  %i217 = lshr i32 %i216, 8
  store i32 %i217, ptr %i215, align 4
  %i218 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i219 = load i32, ptr %i218, align 8
  %i220 = icmp eq i32 %i219, 0
  br i1 %i220, label %bb221, label %bb237

bb221:                                            ; preds = %bb202
  %i222 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i223 = load i32, ptr %i222, align 4
  %i224 = sext i32 %i223 to i64
  %i225 = getelementptr inbounds [512 x i32], ptr @BZ2_rNums, i64 0, i64 %i224
  %i226 = load i32, ptr %i225, align 4
  %i227 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  store i32 %i226, ptr %i227, align 8
  %i228 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i229 = load i32, ptr %i228, align 4
  %i230 = add nsw i32 %i229, 1
  store i32 %i230, ptr %i228, align 4
  %i231 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i232 = load i32, ptr %i231, align 4
  %i233 = icmp eq i32 %i232, 512
  br i1 %i233, label %bb234, label %bb237

bb234:                                            ; preds = %bb221
  %i235 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  store i32 0, ptr %i235, align 4
  br label %bb237

bb237:                                            ; preds = %bb221, %bb234, %bb202
  %i238 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i239 = load i32, ptr %i238, align 8
  %i240 = add nsw i32 %i239, -1
  store i32 %i240, ptr %i238, align 8
  %i241 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i242 = load i32, ptr %i241, align 8
  %i243 = icmp eq i32 %i242, 1
  %i244 = zext i1 %i243 to i64
  %i245 = select i1 %i243, i32 1, i32 0
  %i246 = zext i8 %i214 to i32
  %i247 = xor i32 %i246, %i245
  %i248 = trunc i32 %i247 to i8
  %i249 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i250 = load i32, ptr %i249, align 4
  %i251 = add nsw i32 %i250, 1
  store i32 %i251, ptr %i249, align 4
  %i252 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i253 = load i32, ptr %i252, align 4
  %i254 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i255 = load i32, ptr %i254, align 8
  %i256 = add nsw i32 %i255, 1
  %i257 = icmp eq i32 %i253, %i256
  br i1 %i257, label %bb34, label %bb259

bb259:                                            ; preds = %bb237
  %i260 = zext i8 %i248 to i32
  %i261 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i262 = load i32, ptr %i261, align 8
  %i263 = icmp ne i32 %i260, %i262
  br i1 %i263, label %bb264, label %bb267

bb264:                                            ; preds = %bb259
  %i265 = zext i8 %i248 to i32
  %i266 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %i265, ptr %i266, align 8
  br label %bb34

bb267:                                            ; preds = %bb259
  %i268 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  store i32 3, ptr %i268, align 8
  %i269 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i270 = load i32, ptr %i269, align 4
  %i271 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i272 = load i32, ptr %i271, align 8
  %i273 = mul i32 100000, %i272
  %i274 = icmp uge i32 %i270, %i273
  br i1 %i274, label %bb652, label %bb276

bb276:                                            ; preds = %bb267
  %i277 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 20
  %i278 = load ptr, ptr %i277, align 8
  %i279 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i280 = load i32, ptr %i279, align 4
  %i281 = zext i32 %i280 to i64
  %i282 = getelementptr inbounds i32, ptr %i278, i64 %i281
  %i283 = load i32, ptr %i282, align 4
  %i284 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i283, ptr %i284, align 4
  %i285 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i286 = load i32, ptr %i285, align 4
  %i287 = and i32 %i286, 255
  %i288 = trunc i32 %i287 to i8
  %i289 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i290 = load i32, ptr %i289, align 4
  %i291 = lshr i32 %i290, 8
  store i32 %i291, ptr %i289, align 4
  %i292 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i293 = load i32, ptr %i292, align 8
  %i294 = icmp eq i32 %i293, 0
  br i1 %i294, label %bb295, label %bb311

bb295:                                            ; preds = %bb276
  %i296 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i297 = load i32, ptr %i296, align 4
  %i298 = sext i32 %i297 to i64
  %i299 = getelementptr inbounds [512 x i32], ptr @BZ2_rNums, i64 0, i64 %i298
  %i300 = load i32, ptr %i299, align 4
  %i301 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  store i32 %i300, ptr %i301, align 8
  %i302 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i303 = load i32, ptr %i302, align 4
  %i304 = add nsw i32 %i303, 1
  store i32 %i304, ptr %i302, align 4
  %i305 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i306 = load i32, ptr %i305, align 4
  %i307 = icmp eq i32 %i306, 512
  br i1 %i307, label %bb308, label %bb311

bb308:                                            ; preds = %bb295
  %i309 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  store i32 0, ptr %i309, align 4
  br label %bb311

bb311:                                            ; preds = %bb295, %bb308, %bb276
  %i312 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i313 = load i32, ptr %i312, align 8
  %i314 = add nsw i32 %i313, -1
  store i32 %i314, ptr %i312, align 8
  %i315 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i316 = load i32, ptr %i315, align 8
  %i317 = icmp eq i32 %i316, 1
  %i318 = zext i1 %i317 to i64
  %i319 = select i1 %i317, i32 1, i32 0
  %i320 = zext i8 %i288 to i32
  %i321 = xor i32 %i320, %i319
  %i322 = trunc i32 %i321 to i8
  %i323 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i324 = load i32, ptr %i323, align 4
  %i325 = add nsw i32 %i324, 1
  store i32 %i325, ptr %i323, align 4
  %i326 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i327 = load i32, ptr %i326, align 4
  %i328 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i329 = load i32, ptr %i328, align 8
  %i330 = add nsw i32 %i329, 1
  %i331 = icmp eq i32 %i327, %i330
  br i1 %i331, label %bb34, label %bb333

bb333:                                            ; preds = %bb311
  %i334 = zext i8 %i322 to i32
  %i335 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i336 = load i32, ptr %i335, align 8
  %i337 = icmp ne i32 %i334, %i336
  br i1 %i337, label %bb338, label %bb341

bb338:                                            ; preds = %bb333
  %i339 = zext i8 %i322 to i32
  %i340 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %i339, ptr %i340, align 8
  br label %bb34

bb341:                                            ; preds = %bb333
  %i342 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i343 = load i32, ptr %i342, align 4
  %i344 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i345 = load i32, ptr %i344, align 8
  %i346 = mul i32 100000, %i345
  %i347 = icmp uge i32 %i343, %i346
  br i1 %i347, label %bb652, label %bb349

bb349:                                            ; preds = %bb341
  %i350 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 20
  %i351 = load ptr, ptr %i350, align 8
  %i352 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i353 = load i32, ptr %i352, align 4
  %i354 = zext i32 %i353 to i64
  %i355 = getelementptr inbounds i32, ptr %i351, i64 %i354
  %i356 = load i32, ptr %i355, align 4
  %i357 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i356, ptr %i357, align 4
  %i358 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i359 = load i32, ptr %i358, align 4
  %i360 = and i32 %i359, 255
  %i361 = trunc i32 %i360 to i8
  %i362 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i363 = load i32, ptr %i362, align 4
  %i364 = lshr i32 %i363, 8
  store i32 %i364, ptr %i362, align 4
  %i365 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i366 = load i32, ptr %i365, align 8
  %i367 = icmp eq i32 %i366, 0
  br i1 %i367, label %bb368, label %bb384

bb368:                                            ; preds = %bb349
  %i369 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i370 = load i32, ptr %i369, align 4
  %i371 = sext i32 %i370 to i64
  %i372 = getelementptr inbounds [512 x i32], ptr @BZ2_rNums, i64 0, i64 %i371
  %i373 = load i32, ptr %i372, align 4
  %i374 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  store i32 %i373, ptr %i374, align 8
  %i375 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i376 = load i32, ptr %i375, align 4
  %i377 = add nsw i32 %i376, 1
  store i32 %i377, ptr %i375, align 4
  %i378 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i379 = load i32, ptr %i378, align 4
  %i380 = icmp eq i32 %i379, 512
  br i1 %i380, label %bb381, label %bb384

bb381:                                            ; preds = %bb368
  %i382 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  store i32 0, ptr %i382, align 4
  br label %bb384

bb384:                                            ; preds = %bb368, %bb381, %bb349
  %i385 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i386 = load i32, ptr %i385, align 8
  %i387 = add nsw i32 %i386, -1
  store i32 %i387, ptr %i385, align 8
  %i388 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i389 = load i32, ptr %i388, align 8
  %i390 = icmp eq i32 %i389, 1
  %i391 = zext i1 %i390 to i64
  %i392 = select i1 %i390, i32 1, i32 0
  %i393 = zext i8 %i361 to i32
  %i394 = xor i32 %i393, %i392
  %i395 = trunc i32 %i394 to i8
  %i396 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i397 = load i32, ptr %i396, align 4
  %i398 = add nsw i32 %i397, 1
  store i32 %i398, ptr %i396, align 4
  %i399 = zext i8 %i395 to i32
  %i400 = add nsw i32 %i399, 4
  %i401 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  store i32 %i400, ptr %i401, align 8
  %i402 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i403 = load i32, ptr %i402, align 4
  %i404 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i405 = load i32, ptr %i404, align 8
  %i406 = mul i32 100000, %i405
  %i407 = icmp uge i32 %i403, %i406
  br i1 %i407, label %bb652, label %bb409

bb409:                                            ; preds = %bb384
  %i410 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 20
  %i411 = load ptr, ptr %i410, align 8
  %i412 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i413 = load i32, ptr %i412, align 4
  %i414 = zext i32 %i413 to i64
  %i415 = getelementptr inbounds i32, ptr %i411, i64 %i414
  %i416 = load i32, ptr %i415, align 4
  %i417 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i416, ptr %i417, align 4
  %i418 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i419 = load i32, ptr %i418, align 4
  %i420 = and i32 %i419, 255
  %i421 = trunc i32 %i420 to i8
  %i422 = zext i8 %i421 to i32
  %i423 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %i422, ptr %i423, align 8
  %i424 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i425 = load i32, ptr %i424, align 4
  %i426 = lshr i32 %i425, 8
  store i32 %i426, ptr %i424, align 4
  %i427 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i428 = load i32, ptr %i427, align 8
  %i429 = icmp eq i32 %i428, 0
  br i1 %i429, label %bb430, label %bb446

bb430:                                            ; preds = %bb409
  %i431 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i432 = load i32, ptr %i431, align 4
  %i433 = sext i32 %i432 to i64
  %i434 = getelementptr inbounds [512 x i32], ptr @BZ2_rNums, i64 0, i64 %i433
  %i435 = load i32, ptr %i434, align 4
  %i436 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  store i32 %i435, ptr %i436, align 8
  %i437 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i438 = load i32, ptr %i437, align 4
  %i439 = add nsw i32 %i438, 1
  store i32 %i439, ptr %i437, align 4
  %i440 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i441 = load i32, ptr %i440, align 4
  %i442 = icmp eq i32 %i441, 512
  br i1 %i442, label %bb443, label %bb446

bb443:                                            ; preds = %bb430
  %i444 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  store i32 0, ptr %i444, align 4
  br label %bb446

bb446:                                            ; preds = %bb430, %bb443, %bb409
  %i447 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i448 = load i32, ptr %i447, align 8
  %i449 = add nsw i32 %i448, -1
  store i32 %i449, ptr %i447, align 8
  %i450 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i451 = load i32, ptr %i450, align 8
  %i452 = icmp eq i32 %i451, 1
  %i453 = zext i1 %i452 to i64
  %i454 = select i1 %i452, i32 1, i32 0
  %i455 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i456 = load i32, ptr %i455, align 8
  %i457 = xor i32 %i456, %i454
  store i32 %i457, ptr %i455, align 8
  %i458 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i459 = load i32, ptr %i458, align 4
  %i460 = add nsw i32 %i459, 1
  store i32 %i460, ptr %i458, align 4
  br label %bb34

bb461:                                            ; preds = %bb
  %i462 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 25
  %i463 = load i32, ptr %i462, align 8
  %i464 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 2
  %i465 = load i8, ptr %i464, align 4
  %i466 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  %i467 = load i32, ptr %i466, align 8
  %i468 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i469 = load i32, ptr %i468, align 4
  %i470 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i471 = load i32, ptr %i470, align 8
  %i472 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 20
  %i473 = load ptr, ptr %i472, align 8
  %i474 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i475 = load i32, ptr %i474, align 4
  %i476 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i477 = load ptr, ptr %i476, align 8
  %i478 = getelementptr inbounds %struct.bz_stream, ptr %i477, i32 0, i32 4
  %i479 = load ptr, ptr %i478, align 8
  %i480 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i481 = load ptr, ptr %i480, align 8
  %i482 = getelementptr inbounds %struct.bz_stream, ptr %i481, i32 0, i32 5
  %i483 = load i32, ptr %i482, align 8
  %i484 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i485 = load i32, ptr %i484, align 8
  %i486 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i487 = load i32, ptr %i486, align 8
  %i488 = add nsw i32 %i487, 1
  br label %bb489

bb489:                                            ; preds = %bb574, %bb555, %bb606, %bb587, %bb568, %bb461
  %.027 = phi i32 [ %i475, %bb461 ], [ %i561, %bb568 ], [ %i580, %bb587 ], [ %i613, %bb606 ], [ %i561, %bb555 ], [ %i580, %bb574 ]
  %.022 = phi ptr [ %i479, %bb461 ], [ %.325, %bb568 ], [ %.325, %bb587 ], [ %.325, %bb606 ], [ %.325, %bb555 ], [ %.325, %bb574 ]
  %.018 = phi i32 [ %i471, %bb461 ], [ %i569, %bb568 ], [ %i588, %bb587 ], [ %i612, %bb606 ], [ %.220, %bb555 ], [ %.220, %bb574 ]
  %.014 = phi i32 [ %i469, %bb461 ], [ %i562, %bb568 ], [ %i581, %bb587 ], [ %i614, %bb606 ], [ %i562, %bb555 ], [ %i581, %bb574 ]
  %.011 = phi i32 [ %i467, %bb461 ], [ 2, %bb568 ], [ 3, %bb587 ], [ %i602, %bb606 ], [ 2, %bb555 ], [ 3, %bb574 ]
  %.07 = phi i8 [ %i465, %bb461 ], [ %i532, %bb568 ], [ %i532, %bb587 ], [ %i532, %bb606 ], [ %i532, %bb555 ], [ %i532, %bb574 ]
  %.02 = phi i32 [ %i463, %bb461 ], [ %.35, %bb568 ], [ %.35, %bb587 ], [ %.35, %bb606 ], [ %.35, %bb555 ], [ %.35, %bb574 ]
  %.01 = phi i32 [ %i483, %bb461 ], [ %.3, %bb568 ], [ %.3, %bb587 ], [ %.3, %bb606 ], [ %.3, %bb555 ], [ %.3, %bb574 ]
  %i490 = icmp sgt i32 %.011, 0
  br i1 %i490, label %bb492, label %bb525

bb492:                                            ; preds = %bb489, %bb498
  %.123 = phi ptr [ %i508, %bb498 ], [ %.022, %bb489 ]
  %.112 = phi i32 [ %i507, %bb498 ], [ %.011, %bb489 ]
  %.13 = phi i32 [ %i506, %bb498 ], [ %.02, %bb489 ]
  %.1 = phi i32 [ %i509, %bb498 ], [ %.01, %bb489 ]
  %i493 = icmp eq i32 %.1, 0
  br i1 %i493, label %bb615, label %bb495

bb495:                                            ; preds = %bb492
  %i496 = icmp eq i32 %.112, 1
  br i1 %i496, label %bb511, label %bb498

bb498:                                            ; preds = %bb495
  store i8 %.07, ptr %.123, align 1
  %i499 = shl i32 %.13, 8
  %i500 = lshr i32 %.13, 24
  %i501 = zext i8 %.07 to i32
  %i502 = xor i32 %i500, %i501
  %i503 = zext i32 %i502 to i64
  %i504 = getelementptr inbounds [256 x i32], ptr @BZ2_crc32Table, i64 0, i64 %i503
  %i505 = load i32, ptr %i504, align 4
  %i506 = xor i32 %i499, %i505
  %i507 = add nsw i32 %.112, -1
  %i508 = getelementptr inbounds i8, ptr %.123, i32 1
  %i509 = add i32 %.1, -1
  br label %bb492

bb511:                                            ; preds = %bb548, %bb495, %bb546
  %.128 = phi i32 [ %i542, %bb546 ], [ %.027, %bb495 ], [ %i542, %bb548 ]
  %.224 = phi ptr [ %.325, %bb546 ], [ %.123, %bb495 ], [ %.325, %bb548 ]
  %.119 = phi i32 [ %i547, %bb546 ], [ %.018, %bb495 ], [ %.220, %bb548 ]
  %.115 = phi i32 [ %i543, %bb546 ], [ %.014, %bb495 ], [ %i543, %bb548 ]
  %.18 = phi i8 [ %i532, %bb546 ], [ %.07, %bb495 ], [ %i532, %bb548 ]
  %.24 = phi i32 [ %.35, %bb546 ], [ %.13, %bb495 ], [ %.35, %bb548 ]
  %.2 = phi i32 [ %.3, %bb546 ], [ %.1, %bb495 ], [ %.3, %bb548 ]
  %i512 = icmp eq i32 %.2, 0
  br i1 %i512, label %bb615, label %bb514

bb514:                                            ; preds = %bb511
  store i8 %.18, ptr %.224, align 1
  %i515 = shl i32 %.24, 8
  %i516 = lshr i32 %.24, 24
  %i517 = zext i8 %.18 to i32
  %i518 = xor i32 %i516, %i517
  %i519 = zext i32 %i518 to i64
  %i520 = getelementptr inbounds [256 x i32], ptr @BZ2_crc32Table, i64 0, i64 %i519
  %i521 = load i32, ptr %i520, align 4
  %i522 = xor i32 %i515, %i521
  %i523 = getelementptr inbounds i8, ptr %.224, i32 1
  %i524 = add i32 %.2, -1
  br label %bb525

bb525:                                            ; preds = %bb514, %bb489
  %.229 = phi i32 [ %.128, %bb514 ], [ %.027, %bb489 ]
  %.325 = phi ptr [ %i523, %bb514 ], [ %.022, %bb489 ]
  %.220 = phi i32 [ %.119, %bb514 ], [ %.018, %bb489 ]
  %.216 = phi i32 [ %.115, %bb514 ], [ %.014, %bb489 ]
  %.29 = phi i8 [ %.18, %bb514 ], [ %.07, %bb489 ]
  %.35 = phi i32 [ %i522, %bb514 ], [ %.02, %bb489 ]
  %.3 = phi i32 [ %i524, %bb514 ], [ %.01, %bb489 ]
  %i526 = icmp sgt i32 %.216, %i488
  br i1 %i526, label %bb652, label %bb528

bb528:                                            ; preds = %bb525
  %i529 = icmp eq i32 %.216, %i488
  br i1 %i529, label %bb615, label %bb531

bb531:                                            ; preds = %bb528
  %i532 = trunc i32 %.220 to i8
  %i533 = mul i32 100000, %i485
  %i534 = icmp uge i32 %.229, %i533
  br i1 %i534, label %bb652, label %bb536

bb536:                                            ; preds = %bb531
  %i537 = zext i32 %.229 to i64
  %i538 = getelementptr inbounds i32, ptr %i473, i64 %i537
  %i539 = load i32, ptr %i538, align 4
  %i540 = and i32 %i539, 255
  %i541 = trunc i32 %i540 to i8
  %i542 = lshr i32 %i539, 8
  %i543 = add nsw i32 %.216, 1
  %i544 = zext i8 %i541 to i32
  %i545 = icmp ne i32 %i544, %.220
  br i1 %i545, label %bb546, label %bb548

bb546:                                            ; preds = %bb536
  %i547 = zext i8 %i541 to i32
  br label %bb511

bb548:                                            ; preds = %bb536
  %i549 = icmp eq i32 %i543, %i488
  br i1 %i549, label %bb511, label %bb551

bb551:                                            ; preds = %bb548
  %i552 = mul i32 100000, %i485
  %i553 = icmp uge i32 %i542, %i552
  br i1 %i553, label %bb652, label %bb555

bb555:                                            ; preds = %bb551
  %i556 = zext i32 %i542 to i64
  %i557 = getelementptr inbounds i32, ptr %i473, i64 %i556
  %i558 = load i32, ptr %i557, align 4
  %i559 = and i32 %i558, 255
  %i560 = trunc i32 %i559 to i8
  %i561 = lshr i32 %i558, 8
  %i562 = add nsw i32 %i543, 1
  %i563 = icmp eq i32 %i562, %i488
  br i1 %i563, label %bb489, label %bb565

bb565:                                            ; preds = %bb555
  %i566 = zext i8 %i560 to i32
  %i567 = icmp ne i32 %i566, %.220
  br i1 %i567, label %bb568, label %bb570

bb568:                                            ; preds = %bb565
  %i569 = zext i8 %i560 to i32
  br label %bb489

bb570:                                            ; preds = %bb565
  %i571 = mul i32 100000, %i485
  %i572 = icmp uge i32 %i561, %i571
  br i1 %i572, label %bb652, label %bb574

bb574:                                            ; preds = %bb570
  %i575 = zext i32 %i561 to i64
  %i576 = getelementptr inbounds i32, ptr %i473, i64 %i575
  %i577 = load i32, ptr %i576, align 4
  %i578 = and i32 %i577, 255
  %i579 = trunc i32 %i578 to i8
  %i580 = lshr i32 %i577, 8
  %i581 = add nsw i32 %i562, 1
  %i582 = icmp eq i32 %i581, %i488
  br i1 %i582, label %bb489, label %bb584

bb584:                                            ; preds = %bb574
  %i585 = zext i8 %i579 to i32
  %i586 = icmp ne i32 %i585, %.220
  br i1 %i586, label %bb587, label %bb589

bb587:                                            ; preds = %bb584
  %i588 = zext i8 %i579 to i32
  br label %bb489

bb589:                                            ; preds = %bb584
  %i590 = mul i32 100000, %i485
  %i591 = icmp uge i32 %i580, %i590
  br i1 %i591, label %bb652, label %bb593

bb593:                                            ; preds = %bb589
  %i594 = zext i32 %i580 to i64
  %i595 = getelementptr inbounds i32, ptr %i473, i64 %i594
  %i596 = load i32, ptr %i595, align 4
  %i597 = and i32 %i596, 255
  %i598 = trunc i32 %i597 to i8
  %i599 = lshr i32 %i596, 8
  %i600 = add nsw i32 %i581, 1
  %i601 = zext i8 %i598 to i32
  %i602 = add nsw i32 %i601, 4
  %i603 = mul i32 100000, %i485
  %i604 = icmp uge i32 %i599, %i603
  br i1 %i604, label %bb652, label %bb606

bb606:                                            ; preds = %bb593
  %i607 = zext i32 %i599 to i64
  %i608 = getelementptr inbounds i32, ptr %i473, i64 %i607
  %i609 = load i32, ptr %i608, align 4
  %i610 = and i32 %i609, 255
  %i611 = trunc i32 %i610 to i8
  %i612 = zext i8 %i611 to i32
  %i613 = lshr i32 %i609, 8
  %i614 = add nsw i32 %i600, 1
  br label %bb489

bb615:                                            ; preds = %bb528, %bb511, %bb492
  %.330 = phi i32 [ %.027, %bb492 ], [ %.128, %bb511 ], [ %.229, %bb528 ]
  %.426 = phi ptr [ %.123, %bb492 ], [ %.224, %bb511 ], [ %.325, %bb528 ]
  %.321 = phi i32 [ %.018, %bb492 ], [ %.119, %bb511 ], [ %.220, %bb528 ]
  %.317 = phi i32 [ %.014, %bb492 ], [ %.115, %bb511 ], [ %.216, %bb528 ]
  %.213 = phi i32 [ %.112, %bb492 ], [ 1, %bb511 ], [ 0, %bb528 ]
  %.310 = phi i8 [ %.07, %bb492 ], [ %.18, %bb511 ], [ %.29, %bb528 ]
  %.46 = phi i32 [ %.13, %bb492 ], [ %.24, %bb511 ], [ %.35, %bb528 ]
  %.4 = phi i32 [ %.1, %bb492 ], [ %.2, %bb511 ], [ %.3, %bb528 ]
  %i616 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i617 = load ptr, ptr %i616, align 8
  %i618 = getelementptr inbounds %struct.bz_stream, ptr %i617, i32 0, i32 6
  %i619 = load i32, ptr %i618, align 4
  %i620 = sub i32 %i483, %.4
  %i621 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i622 = load ptr, ptr %i621, align 8
  %i623 = getelementptr inbounds %struct.bz_stream, ptr %i622, i32 0, i32 6
  %i624 = load i32, ptr %i623, align 4
  %i625 = add i32 %i624, %i620
  store i32 %i625, ptr %i623, align 4
  %i626 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i627 = load ptr, ptr %i626, align 8
  %i628 = getelementptr inbounds %struct.bz_stream, ptr %i627, i32 0, i32 6
  %i629 = load i32, ptr %i628, align 4
  %i630 = icmp ult i32 %i629, %i619
  br i1 %i630, label %bb631, label %bb637

bb631:                                            ; preds = %bb615
  %i632 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i633 = load ptr, ptr %i632, align 8
  %i634 = getelementptr inbounds %struct.bz_stream, ptr %i633, i32 0, i32 7
  %i635 = load i32, ptr %i634, align 8
  %i636 = add i32 %i635, 1
  store i32 %i636, ptr %i634, align 8
  br label %bb637

bb637:                                            ; preds = %bb631, %bb615
  %i638 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 25
  store i32 %.46, ptr %i638, align 8
  %i639 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 2
  store i8 %.310, ptr %i639, align 4
  %i640 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  store i32 %.213, ptr %i640, align 8
  %i641 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  store i32 %.317, ptr %i641, align 4
  %i642 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %.321, ptr %i642, align 8
  %i643 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 20
  store ptr %i473, ptr %i643, align 8
  %i644 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %.330, ptr %i644, align 4
  %i645 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i646 = load ptr, ptr %i645, align 8
  %i647 = getelementptr inbounds %struct.bz_stream, ptr %i646, i32 0, i32 4
  store ptr %.426, ptr %i647, align 8
  %i648 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i649 = load ptr, ptr %i648, align 8
  %i650 = getelementptr inbounds %struct.bz_stream, ptr %i649, i32 0, i32 5
  store i32 %.4, ptr %i650, align 8
  br label %bb652

bb652:                                            ; preds = %bb593, %bb589, %bb570, %bb551, %bb531, %bb525, %bb384, %bb341, %bb267, %bb193, %bb115, %bb107, %bb99, %bb35, %bb637
  %.0 = phi i8 [ 0, %bb637 ], [ 0, %bb35 ], [ 0, %bb99 ], [ 1, %bb107 ], [ 1, %bb115 ], [ 1, %bb193 ], [ 1, %bb267 ], [ 1, %bb341 ], [ 1, %bb384 ], [ 1, %bb525 ], [ 1, %bb531 ], [ 1, %bb551 ], [ 1, %bb570 ], [ 1, %bb589 ], [ 1, %bb593 ]
  ret i8 %.0
}

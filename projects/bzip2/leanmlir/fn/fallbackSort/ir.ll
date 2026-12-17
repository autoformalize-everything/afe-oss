; fallbackSort (blocksort.c:211-329), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg


@.str = private unnamed_addr constant [38 x i8] c"      %d work, %d block, ratio %5.2f\0A\00", align 1
@.str.2 = private unnamed_addr constant [28 x i8] c"        bucket sorting ...\0A\00", align 1
@.str.3 = private unnamed_addr constant [23 x i8] c"        depth %6d has \00", align 1
@.str.4 = private unnamed_addr constant [24 x i8] c"%6d unresolved strings\0A\00", align 1
@.str.5 = private unnamed_addr constant [34 x i8] c"        reconstructing block ...\0A\00", align 1
@stderr = external global ptr, align 8

define internal void @fallbackSort(ptr noundef %arg, ptr noundef %arg20, ptr noundef %arg21, i32 noundef %arg22, i32 noundef %arg23) #0 {
bb:
  %i = alloca [257 x i32], align 16
  %i24 = alloca [256 x i32], align 16
  %i25 = icmp sge i32 %arg23, 4
  br i1 %i25, label %bb26, label %bb29

bb26:                                             ; preds = %bb
  %i27 = load ptr, ptr @stderr, align 8
  %i28 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i27, ptr noundef @.str.2) #3
  br label %bb29

bb29:                                             ; preds = %bb26, %bb
  br label %bb30

bb30:                                             ; preds = %bb32, %bb29
  %.011 = phi i32 [ 0, %bb29 ], [ %i36, %bb32 ]
  %i31 = icmp slt i32 %.011, 257
  br i1 %i31, label %bb32, label %bb38

bb32:                                             ; preds = %bb30
  %i33 = sext i32 %.011 to i64
  %i34 = getelementptr inbounds [257 x i32], ptr %i, i64 0, i64 %i33
  store i32 0, ptr %i34, align 4
  %i36 = add nsw i32 %.011, 1
  br label %bb30, !llvm.loop !8

bb38:                                             ; preds = %bb30, %bb40
  %.112 = phi i32 [ %i49, %bb40 ], [ 0, %bb30 ]
  %i39 = icmp slt i32 %.112, %arg22
  br i1 %i39, label %bb40, label %bb51

bb40:                                             ; preds = %bb38
  %i41 = sext i32 %.112 to i64
  %i42 = getelementptr inbounds i8, ptr %arg20, i64 %i41
  %i43 = load i8, ptr %i42, align 1
  %i44 = zext i8 %i43 to i64
  %i45 = getelementptr inbounds [257 x i32], ptr %i, i64 0, i64 %i44
  %i46 = load i32, ptr %i45, align 4
  %i47 = add nsw i32 %i46, 1
  store i32 %i47, ptr %i45, align 4
  %i49 = add nsw i32 %.112, 1
  br label %bb38, !llvm.loop !9

bb51:                                             ; preds = %bb38, %bb53
  %.213 = phi i32 [ %i60, %bb53 ], [ 0, %bb38 ]
  %i52 = icmp slt i32 %.213, 256
  br i1 %i52, label %bb53, label %bb62

bb53:                                             ; preds = %bb51
  %i54 = sext i32 %.213 to i64
  %i55 = getelementptr inbounds [257 x i32], ptr %i, i64 0, i64 %i54
  %i56 = load i32, ptr %i55, align 4
  %i57 = sext i32 %.213 to i64
  %i58 = getelementptr inbounds [256 x i32], ptr %i24, i64 0, i64 %i57
  store i32 %i56, ptr %i58, align 4
  %i60 = add nsw i32 %.213, 1
  br label %bb51, !llvm.loop !10

bb62:                                             ; preds = %bb51, %bb64
  %.314 = phi i32 [ %i74, %bb64 ], [ 1, %bb51 ]
  %i63 = icmp slt i32 %.314, 257
  br i1 %i63, label %bb64, label %bb76

bb64:                                             ; preds = %bb62
  %i65 = sub nsw i32 %.314, 1
  %i66 = sext i32 %i65 to i64
  %i67 = getelementptr inbounds [257 x i32], ptr %i, i64 0, i64 %i66
  %i68 = load i32, ptr %i67, align 4
  %i69 = sext i32 %.314 to i64
  %i70 = getelementptr inbounds [257 x i32], ptr %i, i64 0, i64 %i69
  %i71 = load i32, ptr %i70, align 4
  %i72 = add nsw i32 %i71, %i68
  store i32 %i72, ptr %i70, align 4
  %i74 = add nsw i32 %.314, 1
  br label %bb62, !llvm.loop !11

bb76:                                             ; preds = %bb62, %bb78
  %.415 = phi i32 [ %i92, %bb78 ], [ 0, %bb62 ]
  %i77 = icmp slt i32 %.415, %arg22
  br i1 %i77, label %bb78, label %bb93

bb78:                                             ; preds = %bb76
  %i79 = sext i32 %.415 to i64
  %i80 = getelementptr inbounds i8, ptr %arg20, i64 %i79
  %i81 = load i8, ptr %i80, align 1
  %i82 = zext i8 %i81 to i32
  %i83 = sext i32 %i82 to i64
  %i84 = getelementptr inbounds [257 x i32], ptr %i, i64 0, i64 %i83
  %i85 = load i32, ptr %i84, align 4
  %i86 = sub nsw i32 %i85, 1
  %i87 = sext i32 %i82 to i64
  %i88 = getelementptr inbounds [257 x i32], ptr %i, i64 0, i64 %i87
  store i32 %i86, ptr %i88, align 4
  %i89 = sext i32 %i86 to i64
  %i90 = getelementptr inbounds i32, ptr %arg, i64 %i89
  store i32 %.415, ptr %i90, align 4
  %i92 = add nsw i32 %.415, 1
  br label %bb76, !llvm.loop !12

bb93:                                             ; preds = %bb76
  %i94 = sdiv i32 %arg22, 32
  %i95 = add nsw i32 2, %i94
  br label %bb96

bb96:                                             ; preds = %bb98, %bb93
  %.516 = phi i32 [ 0, %bb93 ], [ %i102, %bb98 ]
  %i97 = icmp slt i32 %.516, %i95
  br i1 %i97, label %bb98, label %bb104

bb98:                                             ; preds = %bb96
  %i99 = sext i32 %.516 to i64
  %i100 = getelementptr inbounds i32, ptr %arg21, i64 %i99
  store i32 0, ptr %i100, align 4
  %i102 = add nsw i32 %.516, 1
  br label %bb96, !llvm.loop !13

bb104:                                            ; preds = %bb96, %bb106
  %.617 = phi i32 [ %i121, %bb106 ], [ 0, %bb96 ]
  %i105 = icmp slt i32 %.617, 256
  br i1 %i105, label %bb106, label %bb123

bb106:                                            ; preds = %bb104
  %i107 = sext i32 %.617 to i64
  %i108 = getelementptr inbounds [257 x i32], ptr %i, i64 0, i64 %i107
  %i109 = load i32, ptr %i108, align 4
  %i110 = and i32 %i109, 31
  %i111 = shl i32 1, %i110
  %i112 = sext i32 %.617 to i64
  %i113 = getelementptr inbounds [257 x i32], ptr %i, i64 0, i64 %i112
  %i114 = load i32, ptr %i113, align 4
  %i115 = ashr i32 %i114, 5
  %i116 = sext i32 %i115 to i64
  %i117 = getelementptr inbounds i32, ptr %arg21, i64 %i116
  %i118 = load i32, ptr %i117, align 4
  %i119 = or i32 %i118, %i111
  store i32 %i119, ptr %i117, align 4
  %i121 = add nsw i32 %.617, 1
  br label %bb104, !llvm.loop !14

bb123:                                            ; preds = %bb104, %bb125
  %.718 = phi i32 [ %i152, %bb125 ], [ 0, %bb104 ]
  %i124 = icmp slt i32 %.718, 32
  br i1 %i124, label %bb125, label %bb154

bb125:                                            ; preds = %bb123
  %i126 = mul nsw i32 2, %.718
  %i127 = add nsw i32 %arg22, %i126
  %i128 = and i32 %i127, 31
  %i129 = shl i32 1, %i128
  %i130 = mul nsw i32 2, %.718
  %i131 = add nsw i32 %arg22, %i130
  %i132 = ashr i32 %i131, 5
  %i133 = sext i32 %i132 to i64
  %i134 = getelementptr inbounds i32, ptr %arg21, i64 %i133
  %i135 = load i32, ptr %i134, align 4
  %i136 = or i32 %i135, %i129
  store i32 %i136, ptr %i134, align 4
  %i137 = mul nsw i32 2, %.718
  %i138 = add nsw i32 %arg22, %i137
  %i139 = add nsw i32 %i138, 1
  %i140 = and i32 %i139, 31
  %i141 = shl i32 1, %i140
  %i142 = xor i32 %i141, -1
  %i143 = mul nsw i32 2, %.718
  %i144 = add nsw i32 %arg22, %i143
  %i145 = add nsw i32 %i144, 1
  %i146 = ashr i32 %i145, 5
  %i147 = sext i32 %i146 to i64
  %i148 = getelementptr inbounds i32, ptr %arg21, i64 %i147
  %i149 = load i32, ptr %i148, align 4
  %i150 = and i32 %i149, %i142
  store i32 %i150, ptr %i148, align 4
  %i152 = add nsw i32 %.718, 1
  br label %bb123, !llvm.loop !15

bb154:                                            ; preds = %bb326, %bb123
  %.010 = phi i32 [ 1, %bb123 ], [ %i327, %bb326 ]
  %i155 = icmp sge i32 %arg23, 4
  br i1 %i155, label %bb156, label %bb159

bb156:                                            ; preds = %bb154
  %i157 = load ptr, ptr @stderr, align 8
  %i158 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i157, ptr noundef @.str.3, i32 noundef %.010) #3
  br label %bb159

bb159:                                            ; preds = %bb156, %bb154
  br label %bb160

bb160:                                            ; preds = %bb162, %bb159
  %.819 = phi i32 [ 0, %bb159 ], [ %i184, %bb162 ]
  %.06 = phi i32 [ 0, %bb159 ], [ %spec.select, %bb162 ]
  %i161 = icmp slt i32 %.819, %arg22
  br i1 %i161, label %bb162, label %bb186

bb162:                                            ; preds = %bb160
  %i163 = ashr i32 %.819, 5
  %i164 = sext i32 %i163 to i64
  %i165 = getelementptr inbounds i32, ptr %arg21, i64 %i164
  %i166 = load i32, ptr %i165, align 4
  %i167 = and i32 %.819, 31
  %i168 = shl i32 1, %i167
  %i169 = and i32 %i166, %i168
  %i170 = icmp ne i32 %i169, 0
  %spec.select = select i1 %i170, i32 %.819, i32 %.06
  %i173 = sext i32 %.819 to i64
  %i174 = getelementptr inbounds i32, ptr %arg, i64 %i173
  %i175 = load i32, ptr %i174, align 4
  %i176 = sub i32 %i175, %.010
  %i177 = icmp slt i32 %i176, 0
  %i179 = add nsw i32 %i176, %arg22
  %.04 = select i1 %i177, i32 %i179, i32 %i176
  %i181 = sext i32 %.04 to i64
  %i182 = getelementptr inbounds i32, ptr %arg20, i64 %i181
  store i32 %spec.select, ptr %i182, align 4
  %i184 = add nsw i32 %.819, 1
  br label %bb160, !llvm.loop !16

bb186:                                            ; preds = %bb160, %bb320
  %.03 = phi i32 [ %i289, %bb320 ], [ -1, %bb160 ]
  %.0 = phi i32 [ %.1, %bb320 ], [ 0, %bb160 ]
  %i187 = add nsw i32 %.03, 1
  br label %bb188

bb188:                                            ; preds = %bb202, %bb186
  %.15 = phi i32 [ %i187, %bb186 ], [ %i203, %bb202 ]
  %i189 = ashr i32 %.15, 5
  %i190 = sext i32 %i189 to i64
  %i191 = getelementptr inbounds i32, ptr %arg21, i64 %i190
  %i192 = load i32, ptr %i191, align 4
  %i193 = and i32 %.15, 31
  %i194 = shl i32 1, %i193
  %i195 = and i32 %i192, %i194
  %i196 = icmp ne i32 %i195, 0
  %i198 = and i32 %.15, 31
  %i199 = icmp ne i32 %i198, 0
  %i201 = select i1 %i196, i1 %i199, i1 false
  br i1 %i201, label %bb202, label %bb204

bb202:                                            ; preds = %bb188
  %i203 = add nsw i32 %.15, 1
  br label %bb188, !llvm.loop !17

bb204:                                            ; preds = %bb188
  %i205 = ashr i32 %.15, 5
  %i206 = sext i32 %i205 to i64
  %i207 = getelementptr inbounds i32, ptr %arg21, i64 %i206
  %i208 = load i32, ptr %i207, align 4
  %i209 = and i32 %.15, 31
  %i210 = shl i32 1, %i209
  %i211 = and i32 %i208, %i210
  %i212 = icmp ne i32 %i211, 0
  br i1 %i212, label %bb214, label %bb235

bb214:                                            ; preds = %bb204, %bb220
  %.2 = phi i32 [ %i221, %bb220 ], [ %.15, %bb204 ]
  %i215 = ashr i32 %.2, 5
  %i216 = sext i32 %i215 to i64
  %i217 = getelementptr inbounds i32, ptr %arg21, i64 %i216
  %i218 = load i32, ptr %i217, align 4
  %i219 = icmp eq i32 %i218, -1
  br i1 %i219, label %bb220, label %bb223

bb220:                                            ; preds = %bb214
  %i221 = add nsw i32 %.2, 32
  br label %bb214, !llvm.loop !18

bb223:                                            ; preds = %bb214, %bb232
  %.3 = phi i32 [ %i233, %bb232 ], [ %.2, %bb214 ]
  %i224 = ashr i32 %.3, 5
  %i225 = sext i32 %i224 to i64
  %i226 = getelementptr inbounds i32, ptr %arg21, i64 %i225
  %i227 = load i32, ptr %i226, align 4
  %i228 = and i32 %.3, 31
  %i229 = shl i32 1, %i228
  %i230 = and i32 %i227, %i229
  %i231 = icmp ne i32 %i230, 0
  br i1 %i231, label %bb232, label %bb235

bb232:                                            ; preds = %bb223
  %i233 = add nsw i32 %.3, 1
  br label %bb223, !llvm.loop !19

bb235:                                            ; preds = %bb223, %bb204
  %.4 = phi i32 [ %.15, %bb204 ], [ %.3, %bb223 ]
  %i236 = sub nsw i32 %.4, 1
  %i237 = icmp sge i32 %i236, %arg22
  br i1 %i237, label %bb321, label %bb240

bb240:                                            ; preds = %bb235, %bb254
  %.5 = phi i32 [ %i255, %bb254 ], [ %.4, %bb235 ]
  %i241 = ashr i32 %.5, 5
  %i242 = sext i32 %i241 to i64
  %i243 = getelementptr inbounds i32, ptr %arg21, i64 %i242
  %i244 = load i32, ptr %i243, align 4
  %i245 = and i32 %.5, 31
  %i246 = shl i32 1, %i245
  %i247 = and i32 %i244, %i246
  %i248 = icmp ne i32 %i247, 0
  %i250 = and i32 %.5, 31
  %i251 = icmp ne i32 %i250, 0
  %i253 = select i1 %i248, i1 false, i1 %i251
  br i1 %i253, label %bb254, label %bb256

bb254:                                            ; preds = %bb240
  %i255 = add nsw i32 %.5, 1
  br label %bb240, !llvm.loop !20

bb256:                                            ; preds = %bb240
  %i257 = ashr i32 %.5, 5
  %i258 = sext i32 %i257 to i64
  %i259 = getelementptr inbounds i32, ptr %arg21, i64 %i258
  %i260 = load i32, ptr %i259, align 4
  %i261 = and i32 %.5, 31
  %i262 = shl i32 1, %i261
  %i263 = and i32 %i260, %i262
  %i264 = icmp ne i32 %i263, 0
  br i1 %i264, label %bb288, label %bb266

bb266:                                            ; preds = %bb256, %bb272
  %.6 = phi i32 [ %i273, %bb272 ], [ %.5, %bb256 ]
  %i267 = ashr i32 %.6, 5
  %i268 = sext i32 %i267 to i64
  %i269 = getelementptr inbounds i32, ptr %arg21, i64 %i268
  %i270 = load i32, ptr %i269, align 4
  %i271 = icmp eq i32 %i270, 0
  br i1 %i271, label %bb272, label %bb275

bb272:                                            ; preds = %bb266
  %i273 = add nsw i32 %.6, 32
  br label %bb266, !llvm.loop !21

bb275:                                            ; preds = %bb266, %bb285
  %.7 = phi i32 [ %i286, %bb285 ], [ %.6, %bb266 ]
  %i276 = ashr i32 %.7, 5
  %i277 = sext i32 %i276 to i64
  %i278 = getelementptr inbounds i32, ptr %arg21, i64 %i277
  %i279 = load i32, ptr %i278, align 4
  %i280 = and i32 %.7, 31
  %i281 = shl i32 1, %i280
  %i282 = and i32 %i279, %i281
  %i283 = icmp ne i32 %i282, 0
  %i284 = xor i1 %i283, true
  br i1 %i284, label %bb285, label %bb288

bb285:                                            ; preds = %bb275
  %i286 = add nsw i32 %.7, 1
  br label %bb275, !llvm.loop !22

bb288:                                            ; preds = %bb275, %bb256
  %.8 = phi i32 [ %.5, %bb256 ], [ %.7, %bb275 ]
  %i289 = sub nsw i32 %.8, 1
  %i290 = icmp sge i32 %i289, %arg22
  br i1 %i290, label %bb321, label %bb292

bb292:                                            ; preds = %bb288
  %i293 = icmp sgt i32 %i289, %i236
  br i1 %i293, label %bb294, label %bb320

bb294:                                            ; preds = %bb292
  %i295 = sub nsw i32 %i289, %i236
  %i296 = add nsw i32 %i295, 1
  %i297 = add nsw i32 %.0, %i296
  call void @fallbackQSort3(ptr noundef %arg, ptr noundef %arg20, i32 noundef %i236, i32 noundef %i289)
  br label %bb298

bb298:                                            ; preds = %bb317, %bb294
  %.9 = phi i32 [ %i236, %bb294 ], [ %i318, %bb317 ]
  %.01 = phi i32 [ -1, %bb294 ], [ %.12, %bb317 ]
  %i299 = icmp sle i32 %.9, %i289
  br i1 %i299, label %bb300, label %bb320

bb300:                                            ; preds = %bb298
  %i301 = sext i32 %.9 to i64
  %i302 = getelementptr inbounds i32, ptr %arg, i64 %i301
  %i303 = load i32, ptr %i302, align 4
  %i304 = zext i32 %i303 to i64
  %i305 = getelementptr inbounds i32, ptr %arg20, i64 %i304
  %i306 = load i32, ptr %i305, align 4
  %i307 = icmp ne i32 %.01, %i306
  br i1 %i307, label %bb308, label %bb317

bb308:                                            ; preds = %bb300
  %i309 = and i32 %.9, 31
  %i310 = shl i32 1, %i309
  %i311 = ashr i32 %.9, 5
  %i312 = sext i32 %i311 to i64
  %i313 = getelementptr inbounds i32, ptr %arg21, i64 %i312
  %i314 = load i32, ptr %i313, align 4
  %i315 = or i32 %i314, %i310
  store i32 %i315, ptr %i313, align 4
  br label %bb317

bb317:                                            ; preds = %bb300, %bb308
  %.12 = phi i32 [ %i306, %bb308 ], [ %.01, %bb300 ]
  %i318 = add nsw i32 %.9, 1
  br label %bb298, !llvm.loop !23

bb320:                                            ; preds = %bb298, %bb292
  %.1 = phi i32 [ %.0, %bb292 ], [ %i297, %bb298 ]
  br label %bb186

bb321:                                            ; preds = %bb288, %bb235
  %i322 = icmp sge i32 %arg23, 4
  br i1 %i322, label %bb323, label %bb326

bb323:                                            ; preds = %bb321
  %i324 = load ptr, ptr @stderr, align 8
  %i325 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i324, ptr noundef @.str.4, i32 noundef %.0) #3
  br label %bb326

bb326:                                            ; preds = %bb323, %bb321
  %i327 = mul nsw i32 %.010, 2
  %i328 = icmp sgt i32 %i327, %arg22
  %i330 = icmp eq i32 %.0, 0
  %or.cond = select i1 %i328, i1 true, i1 %i330
  br i1 %or.cond, label %bb333, label %bb154

bb333:                                            ; preds = %bb326
  %i334 = icmp sge i32 %arg23, 4
  br i1 %i334, label %bb335, label %bb338

bb335:                                            ; preds = %bb333
  %i336 = load ptr, ptr @stderr, align 8
  %i337 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i336, ptr noundef @.str.5) #3
  br label %bb338

bb338:                                            ; preds = %bb335, %bb333
  br label %bb339

bb339:                                            ; preds = %bb349, %bb338
  %.10 = phi i32 [ 0, %bb338 ], [ %i361, %bb349 ]
  %.28 = phi i32 [ 0, %bb338 ], [ %.39, %bb349 ]
  %i340 = icmp slt i32 %.10, %arg22
  br i1 %i340, label %bb342, label %bb362

bb342:                                            ; preds = %bb339, %bb347
  %.39 = phi i32 [ %i348, %bb347 ], [ %.28, %bb339 ]
  %i343 = sext i32 %.39 to i64
  %i344 = getelementptr inbounds [256 x i32], ptr %i24, i64 0, i64 %i343
  %i345 = load i32, ptr %i344, align 4
  %i346 = icmp eq i32 %i345, 0
  br i1 %i346, label %bb347, label %bb349

bb347:                                            ; preds = %bb342
  %i348 = add nsw i32 %.39, 1
  br label %bb342, !llvm.loop !24

bb349:                                            ; preds = %bb342
  %i350 = sext i32 %.39 to i64
  %i351 = getelementptr inbounds [256 x i32], ptr %i24, i64 0, i64 %i350
  %i352 = load i32, ptr %i351, align 4
  %i353 = add nsw i32 %i352, -1
  store i32 %i353, ptr %i351, align 4
  %i354 = trunc i32 %.39 to i8
  %i355 = sext i32 %.10 to i64
  %i356 = getelementptr inbounds i32, ptr %arg, i64 %i355
  %i357 = load i32, ptr %i356, align 4
  %i358 = zext i32 %i357 to i64
  %i359 = getelementptr inbounds i8, ptr %arg20, i64 %i358
  store i8 %i354, ptr %i359, align 1
  %i361 = add nsw i32 %.10, 1
  br label %bb339, !llvm.loop !25

bb362:                                            ; preds = %bb339
  %i363 = icmp slt i32 %.28, 256
  br i1 %i363, label %bb365, label %bb364

bb364:                                            ; preds = %bb362
  call void @BZ2_bz__AssertH__fail(i32 noundef 1005)
  br label %bb365

bb365:                                            ; preds = %bb364, %bb362
  ret void
}

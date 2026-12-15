; mainGtU (blocksort.c:345-469), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define internal zeroext i8 @mainGtU(i32 noundef %arg, i32 noundef %arg5, ptr noundef %arg6, ptr noundef %arg7, i32 noundef %arg8, ptr noundef %arg9) #0 {
bb:
  %i = zext i32 %arg to i64
  %i10 = getelementptr inbounds i8, ptr %arg6, i64 %i
  %i11 = load i8, ptr %i10, align 1
  %i12 = zext i32 %arg5 to i64
  %i13 = getelementptr inbounds i8, ptr %arg6, i64 %i12
  %i14 = load i8, ptr %i13, align 1
  %i15 = zext i8 %i11 to i32
  %i16 = zext i8 %i14 to i32
  %i17 = icmp ne i32 %i15, %i16
  br i1 %i17, label %bb18, label %bb24

bb18:                                             ; preds = %bb
  %i19 = zext i8 %i11 to i32
  %i20 = zext i8 %i14 to i32
  %i21 = icmp sgt i32 %i19, %i20
  %i22 = zext i1 %i21 to i32
  %i23 = trunc i32 %i22 to i8
  br label %bb513

bb24:                                             ; preds = %bb
  %i25 = add i32 %arg, 1
  %i26 = add i32 %arg5, 1
  %i27 = zext i32 %i25 to i64
  %i28 = getelementptr inbounds i8, ptr %arg6, i64 %i27
  %i29 = load i8, ptr %i28, align 1
  %i30 = zext i32 %i26 to i64
  %i31 = getelementptr inbounds i8, ptr %arg6, i64 %i30
  %i32 = load i8, ptr %i31, align 1
  %i33 = zext i8 %i29 to i32
  %i34 = zext i8 %i32 to i32
  %i35 = icmp ne i32 %i33, %i34
  br i1 %i35, label %bb36, label %bb42

bb36:                                             ; preds = %bb24
  %i37 = zext i8 %i29 to i32
  %i38 = zext i8 %i32 to i32
  %i39 = icmp sgt i32 %i37, %i38
  %i40 = zext i1 %i39 to i32
  %i41 = trunc i32 %i40 to i8
  br label %bb513

bb42:                                             ; preds = %bb24
  %i43 = add i32 %i25, 1
  %i44 = add i32 %i26, 1
  %i45 = zext i32 %i43 to i64
  %i46 = getelementptr inbounds i8, ptr %arg6, i64 %i45
  %i47 = load i8, ptr %i46, align 1
  %i48 = zext i32 %i44 to i64
  %i49 = getelementptr inbounds i8, ptr %arg6, i64 %i48
  %i50 = load i8, ptr %i49, align 1
  %i51 = zext i8 %i47 to i32
  %i52 = zext i8 %i50 to i32
  %i53 = icmp ne i32 %i51, %i52
  br i1 %i53, label %bb54, label %bb60

bb54:                                             ; preds = %bb42
  %i55 = zext i8 %i47 to i32
  %i56 = zext i8 %i50 to i32
  %i57 = icmp sgt i32 %i55, %i56
  %i58 = zext i1 %i57 to i32
  %i59 = trunc i32 %i58 to i8
  br label %bb513

bb60:                                             ; preds = %bb42
  %i61 = add i32 %i43, 1
  %i62 = add i32 %i44, 1
  %i63 = zext i32 %i61 to i64
  %i64 = getelementptr inbounds i8, ptr %arg6, i64 %i63
  %i65 = load i8, ptr %i64, align 1
  %i66 = zext i32 %i62 to i64
  %i67 = getelementptr inbounds i8, ptr %arg6, i64 %i66
  %i68 = load i8, ptr %i67, align 1
  %i69 = zext i8 %i65 to i32
  %i70 = zext i8 %i68 to i32
  %i71 = icmp ne i32 %i69, %i70
  br i1 %i71, label %bb72, label %bb78

bb72:                                             ; preds = %bb60
  %i73 = zext i8 %i65 to i32
  %i74 = zext i8 %i68 to i32
  %i75 = icmp sgt i32 %i73, %i74
  %i76 = zext i1 %i75 to i32
  %i77 = trunc i32 %i76 to i8
  br label %bb513

bb78:                                             ; preds = %bb60
  %i79 = add i32 %i61, 1
  %i80 = add i32 %i62, 1
  %i81 = zext i32 %i79 to i64
  %i82 = getelementptr inbounds i8, ptr %arg6, i64 %i81
  %i83 = load i8, ptr %i82, align 1
  %i84 = zext i32 %i80 to i64
  %i85 = getelementptr inbounds i8, ptr %arg6, i64 %i84
  %i86 = load i8, ptr %i85, align 1
  %i87 = zext i8 %i83 to i32
  %i88 = zext i8 %i86 to i32
  %i89 = icmp ne i32 %i87, %i88
  br i1 %i89, label %bb90, label %bb96

bb90:                                             ; preds = %bb78
  %i91 = zext i8 %i83 to i32
  %i92 = zext i8 %i86 to i32
  %i93 = icmp sgt i32 %i91, %i92
  %i94 = zext i1 %i93 to i32
  %i95 = trunc i32 %i94 to i8
  br label %bb513

bb96:                                             ; preds = %bb78
  %i97 = add i32 %i79, 1
  %i98 = add i32 %i80, 1
  %i99 = zext i32 %i97 to i64
  %i100 = getelementptr inbounds i8, ptr %arg6, i64 %i99
  %i101 = load i8, ptr %i100, align 1
  %i102 = zext i32 %i98 to i64
  %i103 = getelementptr inbounds i8, ptr %arg6, i64 %i102
  %i104 = load i8, ptr %i103, align 1
  %i105 = zext i8 %i101 to i32
  %i106 = zext i8 %i104 to i32
  %i107 = icmp ne i32 %i105, %i106
  br i1 %i107, label %bb108, label %bb114

bb108:                                            ; preds = %bb96
  %i109 = zext i8 %i101 to i32
  %i110 = zext i8 %i104 to i32
  %i111 = icmp sgt i32 %i109, %i110
  %i112 = zext i1 %i111 to i32
  %i113 = trunc i32 %i112 to i8
  br label %bb513

bb114:                                            ; preds = %bb96
  %i115 = add i32 %i97, 1
  %i116 = add i32 %i98, 1
  %i117 = zext i32 %i115 to i64
  %i118 = getelementptr inbounds i8, ptr %arg6, i64 %i117
  %i119 = load i8, ptr %i118, align 1
  %i120 = zext i32 %i116 to i64
  %i121 = getelementptr inbounds i8, ptr %arg6, i64 %i120
  %i122 = load i8, ptr %i121, align 1
  %i123 = zext i8 %i119 to i32
  %i124 = zext i8 %i122 to i32
  %i125 = icmp ne i32 %i123, %i124
  br i1 %i125, label %bb126, label %bb132

bb126:                                            ; preds = %bb114
  %i127 = zext i8 %i119 to i32
  %i128 = zext i8 %i122 to i32
  %i129 = icmp sgt i32 %i127, %i128
  %i130 = zext i1 %i129 to i32
  %i131 = trunc i32 %i130 to i8
  br label %bb513

bb132:                                            ; preds = %bb114
  %i133 = add i32 %i115, 1
  %i134 = add i32 %i116, 1
  %i135 = zext i32 %i133 to i64
  %i136 = getelementptr inbounds i8, ptr %arg6, i64 %i135
  %i137 = load i8, ptr %i136, align 1
  %i138 = zext i32 %i134 to i64
  %i139 = getelementptr inbounds i8, ptr %arg6, i64 %i138
  %i140 = load i8, ptr %i139, align 1
  %i141 = zext i8 %i137 to i32
  %i142 = zext i8 %i140 to i32
  %i143 = icmp ne i32 %i141, %i142
  br i1 %i143, label %bb144, label %bb150

bb144:                                            ; preds = %bb132
  %i145 = zext i8 %i137 to i32
  %i146 = zext i8 %i140 to i32
  %i147 = icmp sgt i32 %i145, %i146
  %i148 = zext i1 %i147 to i32
  %i149 = trunc i32 %i148 to i8
  br label %bb513

bb150:                                            ; preds = %bb132
  %i151 = add i32 %i133, 1
  %i152 = add i32 %i134, 1
  %i153 = zext i32 %i151 to i64
  %i154 = getelementptr inbounds i8, ptr %arg6, i64 %i153
  %i155 = load i8, ptr %i154, align 1
  %i156 = zext i32 %i152 to i64
  %i157 = getelementptr inbounds i8, ptr %arg6, i64 %i156
  %i158 = load i8, ptr %i157, align 1
  %i159 = zext i8 %i155 to i32
  %i160 = zext i8 %i158 to i32
  %i161 = icmp ne i32 %i159, %i160
  br i1 %i161, label %bb162, label %bb168

bb162:                                            ; preds = %bb150
  %i163 = zext i8 %i155 to i32
  %i164 = zext i8 %i158 to i32
  %i165 = icmp sgt i32 %i163, %i164
  %i166 = zext i1 %i165 to i32
  %i167 = trunc i32 %i166 to i8
  br label %bb513

bb168:                                            ; preds = %bb150
  %i169 = add i32 %i151, 1
  %i170 = add i32 %i152, 1
  %i171 = zext i32 %i169 to i64
  %i172 = getelementptr inbounds i8, ptr %arg6, i64 %i171
  %i173 = load i8, ptr %i172, align 1
  %i174 = zext i32 %i170 to i64
  %i175 = getelementptr inbounds i8, ptr %arg6, i64 %i174
  %i176 = load i8, ptr %i175, align 1
  %i177 = zext i8 %i173 to i32
  %i178 = zext i8 %i176 to i32
  %i179 = icmp ne i32 %i177, %i178
  br i1 %i179, label %bb180, label %bb186

bb180:                                            ; preds = %bb168
  %i181 = zext i8 %i173 to i32
  %i182 = zext i8 %i176 to i32
  %i183 = icmp sgt i32 %i181, %i182
  %i184 = zext i1 %i183 to i32
  %i185 = trunc i32 %i184 to i8
  br label %bb513

bb186:                                            ; preds = %bb168
  %i187 = add i32 %i169, 1
  %i188 = add i32 %i170, 1
  %i189 = zext i32 %i187 to i64
  %i190 = getelementptr inbounds i8, ptr %arg6, i64 %i189
  %i191 = load i8, ptr %i190, align 1
  %i192 = zext i32 %i188 to i64
  %i193 = getelementptr inbounds i8, ptr %arg6, i64 %i192
  %i194 = load i8, ptr %i193, align 1
  %i195 = zext i8 %i191 to i32
  %i196 = zext i8 %i194 to i32
  %i197 = icmp ne i32 %i195, %i196
  br i1 %i197, label %bb198, label %bb204

bb198:                                            ; preds = %bb186
  %i199 = zext i8 %i191 to i32
  %i200 = zext i8 %i194 to i32
  %i201 = icmp sgt i32 %i199, %i200
  %i202 = zext i1 %i201 to i32
  %i203 = trunc i32 %i202 to i8
  br label %bb513

bb204:                                            ; preds = %bb186
  %i205 = add i32 %i187, 1
  %i206 = add i32 %i188, 1
  %i207 = zext i32 %i205 to i64
  %i208 = getelementptr inbounds i8, ptr %arg6, i64 %i207
  %i209 = load i8, ptr %i208, align 1
  %i210 = zext i32 %i206 to i64
  %i211 = getelementptr inbounds i8, ptr %arg6, i64 %i210
  %i212 = load i8, ptr %i211, align 1
  %i213 = zext i8 %i209 to i32
  %i214 = zext i8 %i212 to i32
  %i215 = icmp ne i32 %i213, %i214
  br i1 %i215, label %bb216, label %bb222

bb216:                                            ; preds = %bb204
  %i217 = zext i8 %i209 to i32
  %i218 = zext i8 %i212 to i32
  %i219 = icmp sgt i32 %i217, %i218
  %i220 = zext i1 %i219 to i32
  %i221 = trunc i32 %i220 to i8
  br label %bb513

bb222:                                            ; preds = %bb204
  %i223 = add i32 %i205, 1
  %i224 = add i32 %i206, 1
  %i225 = add i32 %arg8, 8
  br label %bb226

bb226:                                            ; preds = %bb496, %bb222
  %.04 = phi i32 [ %i225, %bb222 ], [ %i507, %bb496 ]
  %.02 = phi i32 [ %i224, %bb222 ], [ %.13, %bb496 ]
  %.01 = phi i32 [ %i223, %bb222 ], [ %spec.select, %bb496 ]
  %i227 = zext i32 %.01 to i64
  %i228 = getelementptr inbounds i8, ptr %arg6, i64 %i227
  %i229 = load i8, ptr %i228, align 1
  %i230 = zext i32 %.02 to i64
  %i231 = getelementptr inbounds i8, ptr %arg6, i64 %i230
  %i232 = load i8, ptr %i231, align 1
  %i233 = zext i8 %i229 to i32
  %i234 = zext i8 %i232 to i32
  %i235 = icmp ne i32 %i233, %i234
  br i1 %i235, label %bb236, label %bb242

bb236:                                            ; preds = %bb226
  %i237 = zext i8 %i229 to i32
  %i238 = zext i8 %i232 to i32
  %i239 = icmp sgt i32 %i237, %i238
  %i240 = zext i1 %i239 to i32
  %i241 = trunc i32 %i240 to i8
  br label %bb513

bb242:                                            ; preds = %bb226
  %i243 = zext i32 %.01 to i64
  %i244 = getelementptr inbounds i16, ptr %arg7, i64 %i243
  %i245 = load i16, ptr %i244, align 2
  %i246 = zext i32 %.02 to i64
  %i247 = getelementptr inbounds i16, ptr %arg7, i64 %i246
  %i248 = load i16, ptr %i247, align 2
  %i249 = zext i16 %i245 to i32
  %i250 = zext i16 %i248 to i32
  %i251 = icmp ne i32 %i249, %i250
  br i1 %i251, label %bb252, label %bb258

bb252:                                            ; preds = %bb242
  %i253 = zext i16 %i245 to i32
  %i254 = zext i16 %i248 to i32
  %i255 = icmp sgt i32 %i253, %i254
  %i256 = zext i1 %i255 to i32
  %i257 = trunc i32 %i256 to i8
  br label %bb513

bb258:                                            ; preds = %bb242
  %i259 = add i32 %.01, 1
  %i260 = add i32 %.02, 1
  %i261 = zext i32 %i259 to i64
  %i262 = getelementptr inbounds i8, ptr %arg6, i64 %i261
  %i263 = load i8, ptr %i262, align 1
  %i264 = zext i32 %i260 to i64
  %i265 = getelementptr inbounds i8, ptr %arg6, i64 %i264
  %i266 = load i8, ptr %i265, align 1
  %i267 = zext i8 %i263 to i32
  %i268 = zext i8 %i266 to i32
  %i269 = icmp ne i32 %i267, %i268
  br i1 %i269, label %bb270, label %bb276

bb270:                                            ; preds = %bb258
  %i271 = zext i8 %i263 to i32
  %i272 = zext i8 %i266 to i32
  %i273 = icmp sgt i32 %i271, %i272
  %i274 = zext i1 %i273 to i32
  %i275 = trunc i32 %i274 to i8
  br label %bb513

bb276:                                            ; preds = %bb258
  %i277 = zext i32 %i259 to i64
  %i278 = getelementptr inbounds i16, ptr %arg7, i64 %i277
  %i279 = load i16, ptr %i278, align 2
  %i280 = zext i32 %i260 to i64
  %i281 = getelementptr inbounds i16, ptr %arg7, i64 %i280
  %i282 = load i16, ptr %i281, align 2
  %i283 = zext i16 %i279 to i32
  %i284 = zext i16 %i282 to i32
  %i285 = icmp ne i32 %i283, %i284
  br i1 %i285, label %bb286, label %bb292

bb286:                                            ; preds = %bb276
  %i287 = zext i16 %i279 to i32
  %i288 = zext i16 %i282 to i32
  %i289 = icmp sgt i32 %i287, %i288
  %i290 = zext i1 %i289 to i32
  %i291 = trunc i32 %i290 to i8
  br label %bb513

bb292:                                            ; preds = %bb276
  %i293 = add i32 %i259, 1
  %i294 = add i32 %i260, 1
  %i295 = zext i32 %i293 to i64
  %i296 = getelementptr inbounds i8, ptr %arg6, i64 %i295
  %i297 = load i8, ptr %i296, align 1
  %i298 = zext i32 %i294 to i64
  %i299 = getelementptr inbounds i8, ptr %arg6, i64 %i298
  %i300 = load i8, ptr %i299, align 1
  %i301 = zext i8 %i297 to i32
  %i302 = zext i8 %i300 to i32
  %i303 = icmp ne i32 %i301, %i302
  br i1 %i303, label %bb304, label %bb310

bb304:                                            ; preds = %bb292
  %i305 = zext i8 %i297 to i32
  %i306 = zext i8 %i300 to i32
  %i307 = icmp sgt i32 %i305, %i306
  %i308 = zext i1 %i307 to i32
  %i309 = trunc i32 %i308 to i8
  br label %bb513

bb310:                                            ; preds = %bb292
  %i311 = zext i32 %i293 to i64
  %i312 = getelementptr inbounds i16, ptr %arg7, i64 %i311
  %i313 = load i16, ptr %i312, align 2
  %i314 = zext i32 %i294 to i64
  %i315 = getelementptr inbounds i16, ptr %arg7, i64 %i314
  %i316 = load i16, ptr %i315, align 2
  %i317 = zext i16 %i313 to i32
  %i318 = zext i16 %i316 to i32
  %i319 = icmp ne i32 %i317, %i318
  br i1 %i319, label %bb320, label %bb326

bb320:                                            ; preds = %bb310
  %i321 = zext i16 %i313 to i32
  %i322 = zext i16 %i316 to i32
  %i323 = icmp sgt i32 %i321, %i322
  %i324 = zext i1 %i323 to i32
  %i325 = trunc i32 %i324 to i8
  br label %bb513

bb326:                                            ; preds = %bb310
  %i327 = add i32 %i293, 1
  %i328 = add i32 %i294, 1
  %i329 = zext i32 %i327 to i64
  %i330 = getelementptr inbounds i8, ptr %arg6, i64 %i329
  %i331 = load i8, ptr %i330, align 1
  %i332 = zext i32 %i328 to i64
  %i333 = getelementptr inbounds i8, ptr %arg6, i64 %i332
  %i334 = load i8, ptr %i333, align 1
  %i335 = zext i8 %i331 to i32
  %i336 = zext i8 %i334 to i32
  %i337 = icmp ne i32 %i335, %i336
  br i1 %i337, label %bb338, label %bb344

bb338:                                            ; preds = %bb326
  %i339 = zext i8 %i331 to i32
  %i340 = zext i8 %i334 to i32
  %i341 = icmp sgt i32 %i339, %i340
  %i342 = zext i1 %i341 to i32
  %i343 = trunc i32 %i342 to i8
  br label %bb513

bb344:                                            ; preds = %bb326
  %i345 = zext i32 %i327 to i64
  %i346 = getelementptr inbounds i16, ptr %arg7, i64 %i345
  %i347 = load i16, ptr %i346, align 2
  %i348 = zext i32 %i328 to i64
  %i349 = getelementptr inbounds i16, ptr %arg7, i64 %i348
  %i350 = load i16, ptr %i349, align 2
  %i351 = zext i16 %i347 to i32
  %i352 = zext i16 %i350 to i32
  %i353 = icmp ne i32 %i351, %i352
  br i1 %i353, label %bb354, label %bb360

bb354:                                            ; preds = %bb344
  %i355 = zext i16 %i347 to i32
  %i356 = zext i16 %i350 to i32
  %i357 = icmp sgt i32 %i355, %i356
  %i358 = zext i1 %i357 to i32
  %i359 = trunc i32 %i358 to i8
  br label %bb513

bb360:                                            ; preds = %bb344
  %i361 = add i32 %i327, 1
  %i362 = add i32 %i328, 1
  %i363 = zext i32 %i361 to i64
  %i364 = getelementptr inbounds i8, ptr %arg6, i64 %i363
  %i365 = load i8, ptr %i364, align 1
  %i366 = zext i32 %i362 to i64
  %i367 = getelementptr inbounds i8, ptr %arg6, i64 %i366
  %i368 = load i8, ptr %i367, align 1
  %i369 = zext i8 %i365 to i32
  %i370 = zext i8 %i368 to i32
  %i371 = icmp ne i32 %i369, %i370
  br i1 %i371, label %bb372, label %bb378

bb372:                                            ; preds = %bb360
  %i373 = zext i8 %i365 to i32
  %i374 = zext i8 %i368 to i32
  %i375 = icmp sgt i32 %i373, %i374
  %i376 = zext i1 %i375 to i32
  %i377 = trunc i32 %i376 to i8
  br label %bb513

bb378:                                            ; preds = %bb360
  %i379 = zext i32 %i361 to i64
  %i380 = getelementptr inbounds i16, ptr %arg7, i64 %i379
  %i381 = load i16, ptr %i380, align 2
  %i382 = zext i32 %i362 to i64
  %i383 = getelementptr inbounds i16, ptr %arg7, i64 %i382
  %i384 = load i16, ptr %i383, align 2
  %i385 = zext i16 %i381 to i32
  %i386 = zext i16 %i384 to i32
  %i387 = icmp ne i32 %i385, %i386
  br i1 %i387, label %bb388, label %bb394

bb388:                                            ; preds = %bb378
  %i389 = zext i16 %i381 to i32
  %i390 = zext i16 %i384 to i32
  %i391 = icmp sgt i32 %i389, %i390
  %i392 = zext i1 %i391 to i32
  %i393 = trunc i32 %i392 to i8
  br label %bb513

bb394:                                            ; preds = %bb378
  %i395 = add i32 %i361, 1
  %i396 = add i32 %i362, 1
  %i397 = zext i32 %i395 to i64
  %i398 = getelementptr inbounds i8, ptr %arg6, i64 %i397
  %i399 = load i8, ptr %i398, align 1
  %i400 = zext i32 %i396 to i64
  %i401 = getelementptr inbounds i8, ptr %arg6, i64 %i400
  %i402 = load i8, ptr %i401, align 1
  %i403 = zext i8 %i399 to i32
  %i404 = zext i8 %i402 to i32
  %i405 = icmp ne i32 %i403, %i404
  br i1 %i405, label %bb406, label %bb412

bb406:                                            ; preds = %bb394
  %i407 = zext i8 %i399 to i32
  %i408 = zext i8 %i402 to i32
  %i409 = icmp sgt i32 %i407, %i408
  %i410 = zext i1 %i409 to i32
  %i411 = trunc i32 %i410 to i8
  br label %bb513

bb412:                                            ; preds = %bb394
  %i413 = zext i32 %i395 to i64
  %i414 = getelementptr inbounds i16, ptr %arg7, i64 %i413
  %i415 = load i16, ptr %i414, align 2
  %i416 = zext i32 %i396 to i64
  %i417 = getelementptr inbounds i16, ptr %arg7, i64 %i416
  %i418 = load i16, ptr %i417, align 2
  %i419 = zext i16 %i415 to i32
  %i420 = zext i16 %i418 to i32
  %i421 = icmp ne i32 %i419, %i420
  br i1 %i421, label %bb422, label %bb428

bb422:                                            ; preds = %bb412
  %i423 = zext i16 %i415 to i32
  %i424 = zext i16 %i418 to i32
  %i425 = icmp sgt i32 %i423, %i424
  %i426 = zext i1 %i425 to i32
  %i427 = trunc i32 %i426 to i8
  br label %bb513

bb428:                                            ; preds = %bb412
  %i429 = add i32 %i395, 1
  %i430 = add i32 %i396, 1
  %i431 = zext i32 %i429 to i64
  %i432 = getelementptr inbounds i8, ptr %arg6, i64 %i431
  %i433 = load i8, ptr %i432, align 1
  %i434 = zext i32 %i430 to i64
  %i435 = getelementptr inbounds i8, ptr %arg6, i64 %i434
  %i436 = load i8, ptr %i435, align 1
  %i437 = zext i8 %i433 to i32
  %i438 = zext i8 %i436 to i32
  %i439 = icmp ne i32 %i437, %i438
  br i1 %i439, label %bb440, label %bb446

bb440:                                            ; preds = %bb428
  %i441 = zext i8 %i433 to i32
  %i442 = zext i8 %i436 to i32
  %i443 = icmp sgt i32 %i441, %i442
  %i444 = zext i1 %i443 to i32
  %i445 = trunc i32 %i444 to i8
  br label %bb513

bb446:                                            ; preds = %bb428
  %i447 = zext i32 %i429 to i64
  %i448 = getelementptr inbounds i16, ptr %arg7, i64 %i447
  %i449 = load i16, ptr %i448, align 2
  %i450 = zext i32 %i430 to i64
  %i451 = getelementptr inbounds i16, ptr %arg7, i64 %i450
  %i452 = load i16, ptr %i451, align 2
  %i453 = zext i16 %i449 to i32
  %i454 = zext i16 %i452 to i32
  %i455 = icmp ne i32 %i453, %i454
  br i1 %i455, label %bb456, label %bb462

bb456:                                            ; preds = %bb446
  %i457 = zext i16 %i449 to i32
  %i458 = zext i16 %i452 to i32
  %i459 = icmp sgt i32 %i457, %i458
  %i460 = zext i1 %i459 to i32
  %i461 = trunc i32 %i460 to i8
  br label %bb513

bb462:                                            ; preds = %bb446
  %i463 = add i32 %i429, 1
  %i464 = add i32 %i430, 1
  %i465 = zext i32 %i463 to i64
  %i466 = getelementptr inbounds i8, ptr %arg6, i64 %i465
  %i467 = load i8, ptr %i466, align 1
  %i468 = zext i32 %i464 to i64
  %i469 = getelementptr inbounds i8, ptr %arg6, i64 %i468
  %i470 = load i8, ptr %i469, align 1
  %i471 = zext i8 %i467 to i32
  %i472 = zext i8 %i470 to i32
  %i473 = icmp ne i32 %i471, %i472
  br i1 %i473, label %bb474, label %bb480

bb474:                                            ; preds = %bb462
  %i475 = zext i8 %i467 to i32
  %i476 = zext i8 %i470 to i32
  %i477 = icmp sgt i32 %i475, %i476
  %i478 = zext i1 %i477 to i32
  %i479 = trunc i32 %i478 to i8
  br label %bb513

bb480:                                            ; preds = %bb462
  %i481 = zext i32 %i463 to i64
  %i482 = getelementptr inbounds i16, ptr %arg7, i64 %i481
  %i483 = load i16, ptr %i482, align 2
  %i484 = zext i32 %i464 to i64
  %i485 = getelementptr inbounds i16, ptr %arg7, i64 %i484
  %i486 = load i16, ptr %i485, align 2
  %i487 = zext i16 %i483 to i32
  %i488 = zext i16 %i486 to i32
  %i489 = icmp ne i32 %i487, %i488
  br i1 %i489, label %bb490, label %bb496

bb490:                                            ; preds = %bb480
  %i491 = zext i16 %i483 to i32
  %i492 = zext i16 %i486 to i32
  %i493 = icmp sgt i32 %i491, %i492
  %i494 = zext i1 %i493 to i32
  %i495 = trunc i32 %i494 to i8
  br label %bb513

bb496:                                            ; preds = %bb480
  %i497 = add i32 %i463, 1
  %i498 = add i32 %i464, 1
  %i499 = icmp uge i32 %i497, %arg8
  %i501 = sub i32 %i497, %arg8
  %spec.select = select i1 %i499, i32 %i501, i32 %i497
  %i503 = icmp uge i32 %i498, %arg8
  %i505 = sub i32 %i498, %arg8
  %.13 = select i1 %i503, i32 %i505, i32 %i498
  %i507 = sub nsw i32 %.04, 8
  %i508 = load i32, ptr %arg9, align 4
  %i509 = add nsw i32 %i508, -1
  store i32 %i509, ptr %arg9, align 4
  %i511 = icmp sge i32 %i507, 0
  br i1 %i511, label %bb226, label %bb513, !llvm.loop !61

bb513:                                            ; preds = %bb496, %bb490, %bb474, %bb456, %bb440, %bb422, %bb406, %bb388, %bb372, %bb354, %bb338, %bb320, %bb304, %bb286, %bb270, %bb252, %bb236, %bb216, %bb198, %bb180, %bb162, %bb144, %bb126, %bb108, %bb90, %bb72, %bb54, %bb36, %bb18
  %.0 = phi i8 [ %i23, %bb18 ], [ %i41, %bb36 ], [ %i59, %bb54 ], [ %i77, %bb72 ], [ %i95, %bb90 ], [ %i113, %bb108 ], [ %i131, %bb126 ], [ %i149, %bb144 ], [ %i167, %bb162 ], [ %i185, %bb180 ], [ %i203, %bb198 ], [ %i221, %bb216 ], [ %i241, %bb236 ], [ %i257, %bb252 ], [ %i275, %bb270 ], [ %i291, %bb286 ], [ %i309, %bb304 ], [ %i325, %bb320 ], [ %i343, %bb338 ], [ %i359, %bb354 ], [ %i377, %bb372 ], [ %i393, %bb388 ], [ %i411, %bb406 ], [ %i427, %bb422 ], [ %i445, %bb440 ], [ %i461, %bb456 ], [ %i479, %bb474 ], [ %i495, %bb490 ], [ 0, %bb496 ]
  ret i8 %.0
}

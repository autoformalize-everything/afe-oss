; mainSort (blocksort.c:750-1011), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg


@.str = private unnamed_addr constant [38 x i8] c"      %d work, %d block, ratio %5.2f\0A\00", align 1
@.str.2 = private unnamed_addr constant [28 x i8] c"        bucket sorting ...\0A\00", align 1
@.str.6 = private unnamed_addr constant [34 x i8] c"        main sort initialise ...\0A\00", align 1
@.str.7 = private unnamed_addr constant [48 x i8] c"        qsort [0x%x, 0x%x]   done %d   this %d\0A\00", align 1
@.str.8 = private unnamed_addr constant [44 x i8] c"        %d pointers, %d sorted, %d scanned\0A\00", align 1
@stderr = external global ptr, align 8

define internal void @mainSort(ptr noundef %arg, ptr noundef %arg23, ptr noundef %arg24, ptr noundef %arg25, i32 noundef %arg26, i32 noundef %arg27, ptr noundef %arg28) #0 {
bb:
  %i = alloca [256 x i32], align 16
  %i29 = alloca [256 x i8], align 16
  %i30 = alloca [256 x i32], align 16
  %i31 = alloca [256 x i32], align 16
  %i32 = icmp sge i32 %arg27, 4
  br i1 %i32, label %bb33, label %bb36

bb33:                                             ; preds = %bb
  %i34 = load ptr, ptr @stderr, align 8
  %i35 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i34, ptr noundef @.str.6) #3
  br label %bb36

bb36:                                             ; preds = %bb33, %bb
  br label %bb37

bb37:                                             ; preds = %bb39, %bb36
  %.013 = phi i32 [ 65536, %bb36 ], [ %i43, %bb39 ]
  %i38 = icmp sge i32 %.013, 0
  br i1 %i38, label %bb39, label %bb44

bb39:                                             ; preds = %bb37
  %i40 = sext i32 %.013 to i64
  %i41 = getelementptr inbounds i32, ptr %arg25, i64 %i40
  store i32 0, ptr %i41, align 4
  %i43 = add nsw i32 %.013, -1
  br label %bb37, !llvm.loop !26

bb44:                                             ; preds = %bb37
  %i45 = getelementptr inbounds i8, ptr %arg23, i64 0
  %i46 = load i8, ptr %i45, align 1
  %i47 = zext i8 %i46 to i32
  %i48 = shl i32 %i47, 8
  %i49 = sub nsw i32 %arg26, 1
  br label %bb50

bb50:                                             ; preds = %bb52, %bb44
  %.114 = phi i32 [ %i49, %bb44 ], [ %i116, %bb52 ]
  %.08 = phi i32 [ %i48, %bb44 ], [ %i110, %bb52 ]
  %i51 = icmp sge i32 %.114, 3
  br i1 %i51, label %bb52, label %bb118

bb52:                                             ; preds = %bb50
  %i53 = sext i32 %.114 to i64
  %i54 = getelementptr inbounds i16, ptr %arg24, i64 %i53
  store i16 0, ptr %i54, align 2
  %i55 = ashr i32 %.08, 8
  %i56 = sext i32 %.114 to i64
  %i57 = getelementptr inbounds i8, ptr %arg23, i64 %i56
  %i58 = load i8, ptr %i57, align 1
  %i59 = zext i8 %i58 to i16
  %i60 = zext i16 %i59 to i32
  %i61 = shl i32 %i60, 8
  %i62 = or i32 %i55, %i61
  %i63 = sext i32 %i62 to i64
  %i64 = getelementptr inbounds i32, ptr %arg25, i64 %i63
  %i65 = load i32, ptr %i64, align 4
  %i66 = add i32 %i65, 1
  store i32 %i66, ptr %i64, align 4
  %i67 = sub nsw i32 %.114, 1
  %i68 = sext i32 %i67 to i64
  %i69 = getelementptr inbounds i16, ptr %arg24, i64 %i68
  store i16 0, ptr %i69, align 2
  %i70 = ashr i32 %i62, 8
  %i71 = sub nsw i32 %.114, 1
  %i72 = sext i32 %i71 to i64
  %i73 = getelementptr inbounds i8, ptr %arg23, i64 %i72
  %i74 = load i8, ptr %i73, align 1
  %i75 = zext i8 %i74 to i16
  %i76 = zext i16 %i75 to i32
  %i77 = shl i32 %i76, 8
  %i78 = or i32 %i70, %i77
  %i79 = sext i32 %i78 to i64
  %i80 = getelementptr inbounds i32, ptr %arg25, i64 %i79
  %i81 = load i32, ptr %i80, align 4
  %i82 = add i32 %i81, 1
  store i32 %i82, ptr %i80, align 4
  %i83 = sub nsw i32 %.114, 2
  %i84 = sext i32 %i83 to i64
  %i85 = getelementptr inbounds i16, ptr %arg24, i64 %i84
  store i16 0, ptr %i85, align 2
  %i86 = ashr i32 %i78, 8
  %i87 = sub nsw i32 %.114, 2
  %i88 = sext i32 %i87 to i64
  %i89 = getelementptr inbounds i8, ptr %arg23, i64 %i88
  %i90 = load i8, ptr %i89, align 1
  %i91 = zext i8 %i90 to i16
  %i92 = zext i16 %i91 to i32
  %i93 = shl i32 %i92, 8
  %i94 = or i32 %i86, %i93
  %i95 = sext i32 %i94 to i64
  %i96 = getelementptr inbounds i32, ptr %arg25, i64 %i95
  %i97 = load i32, ptr %i96, align 4
  %i98 = add i32 %i97, 1
  store i32 %i98, ptr %i96, align 4
  %i99 = sub nsw i32 %.114, 3
  %i100 = sext i32 %i99 to i64
  %i101 = getelementptr inbounds i16, ptr %arg24, i64 %i100
  store i16 0, ptr %i101, align 2
  %i102 = ashr i32 %i94, 8
  %i103 = sub nsw i32 %.114, 3
  %i104 = sext i32 %i103 to i64
  %i105 = getelementptr inbounds i8, ptr %arg23, i64 %i104
  %i106 = load i8, ptr %i105, align 1
  %i107 = zext i8 %i106 to i16
  %i108 = zext i16 %i107 to i32
  %i109 = shl i32 %i108, 8
  %i110 = or i32 %i102, %i109
  %i111 = sext i32 %i110 to i64
  %i112 = getelementptr inbounds i32, ptr %arg25, i64 %i111
  %i113 = load i32, ptr %i112, align 4
  %i114 = add i32 %i113, 1
  store i32 %i114, ptr %i112, align 4
  %i116 = sub nsw i32 %.114, 4
  br label %bb50, !llvm.loop !27

bb118:                                            ; preds = %bb50, %bb120
  %.215 = phi i32 [ %i136, %bb120 ], [ %.114, %bb50 ]
  %.19 = phi i32 [ %i130, %bb120 ], [ %.08, %bb50 ]
  %i119 = icmp sge i32 %.215, 0
  br i1 %i119, label %bb120, label %bb138

bb120:                                            ; preds = %bb118
  %i121 = sext i32 %.215 to i64
  %i122 = getelementptr inbounds i16, ptr %arg24, i64 %i121
  store i16 0, ptr %i122, align 2
  %i123 = ashr i32 %.19, 8
  %i124 = sext i32 %.215 to i64
  %i125 = getelementptr inbounds i8, ptr %arg23, i64 %i124
  %i126 = load i8, ptr %i125, align 1
  %i127 = zext i8 %i126 to i16
  %i128 = zext i16 %i127 to i32
  %i129 = shl i32 %i128, 8
  %i130 = or i32 %i123, %i129
  %i131 = sext i32 %i130 to i64
  %i132 = getelementptr inbounds i32, ptr %arg25, i64 %i131
  %i133 = load i32, ptr %i132, align 4
  %i134 = add i32 %i133, 1
  store i32 %i134, ptr %i132, align 4
  %i136 = add nsw i32 %.215, -1
  br label %bb118, !llvm.loop !28

bb138:                                            ; preds = %bb118, %bb140
  %.316 = phi i32 [ %i151, %bb140 ], [ 0, %bb118 ]
  %i139 = icmp slt i32 %.316, 34
  br i1 %i139, label %bb140, label %bb152

bb140:                                            ; preds = %bb138
  %i141 = sext i32 %.316 to i64
  %i142 = getelementptr inbounds i8, ptr %arg23, i64 %i141
  %i143 = load i8, ptr %i142, align 1
  %i144 = add nsw i32 %arg26, %.316
  %i145 = sext i32 %i144 to i64
  %i146 = getelementptr inbounds i8, ptr %arg23, i64 %i145
  store i8 %i143, ptr %i146, align 1
  %i147 = add nsw i32 %arg26, %.316
  %i148 = sext i32 %i147 to i64
  %i149 = getelementptr inbounds i16, ptr %arg24, i64 %i148
  store i16 0, ptr %i149, align 2
  %i151 = add nsw i32 %.316, 1
  br label %bb138, !llvm.loop !29

bb152:                                            ; preds = %bb138
  %i153 = icmp sge i32 %arg27, 4
  br i1 %i153, label %bb154, label %bb157

bb154:                                            ; preds = %bb152
  %i155 = load ptr, ptr @stderr, align 8
  %i156 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i155, ptr noundef @.str.2) #3
  br label %bb157

bb157:                                            ; preds = %bb154, %bb152
  br label %bb158

bb158:                                            ; preds = %bb160, %bb157
  %.417 = phi i32 [ 1, %bb157 ], [ %i170, %bb160 ]
  %i159 = icmp sle i32 %.417, 65536
  br i1 %i159, label %bb160, label %bb171

bb160:                                            ; preds = %bb158
  %i161 = sub nsw i32 %.417, 1
  %i162 = sext i32 %i161 to i64
  %i163 = getelementptr inbounds i32, ptr %arg25, i64 %i162
  %i164 = load i32, ptr %i163, align 4
  %i165 = sext i32 %.417 to i64
  %i166 = getelementptr inbounds i32, ptr %arg25, i64 %i165
  %i167 = load i32, ptr %i166, align 4
  %i168 = add i32 %i167, %i164
  store i32 %i168, ptr %i166, align 4
  %i170 = add nsw i32 %.417, 1
  br label %bb158, !llvm.loop !30

bb171:                                            ; preds = %bb158
  %i172 = getelementptr inbounds i8, ptr %arg23, i64 0
  %i173 = load i8, ptr %i172, align 1
  %i174 = zext i8 %i173 to i32
  %i175 = shl i32 %i174, 8
  %i176 = trunc i32 %i175 to i16
  %i177 = sub nsw i32 %arg26, 1
  br label %bb178

bb178:                                            ; preds = %bb180, %bb171
  %.518 = phi i32 [ %i177, %bb171 ], [ %i256, %bb180 ]
  %.02 = phi i16 [ %i176, %bb171 ], [ %i245, %bb180 ]
  %i179 = icmp sge i32 %.518, 3
  br i1 %i179, label %bb180, label %bb258

bb180:                                            ; preds = %bb178
  %i181 = zext i16 %.02 to i32
  %i182 = ashr i32 %i181, 8
  %i183 = sext i32 %.518 to i64
  %i184 = getelementptr inbounds i8, ptr %arg23, i64 %i183
  %i185 = load i8, ptr %i184, align 1
  %i186 = zext i8 %i185 to i32
  %i187 = shl i32 %i186, 8
  %i188 = or i32 %i182, %i187
  %i189 = trunc i32 %i188 to i16
  %i190 = zext i16 %i189 to i64
  %i191 = getelementptr inbounds i32, ptr %arg25, i64 %i190
  %i192 = load i32, ptr %i191, align 4
  %i193 = sub i32 %i192, 1
  %i194 = zext i16 %i189 to i64
  %i195 = getelementptr inbounds i32, ptr %arg25, i64 %i194
  store i32 %i193, ptr %i195, align 4
  %i196 = sext i32 %i193 to i64
  %i197 = getelementptr inbounds i32, ptr %arg, i64 %i196
  store i32 %.518, ptr %i197, align 4
  %i198 = zext i16 %i189 to i32
  %i199 = ashr i32 %i198, 8
  %i200 = sub nsw i32 %.518, 1
  %i201 = sext i32 %i200 to i64
  %i202 = getelementptr inbounds i8, ptr %arg23, i64 %i201
  %i203 = load i8, ptr %i202, align 1
  %i204 = zext i8 %i203 to i32
  %i205 = shl i32 %i204, 8
  %i206 = or i32 %i199, %i205
  %i207 = trunc i32 %i206 to i16
  %i208 = zext i16 %i207 to i64
  %i209 = getelementptr inbounds i32, ptr %arg25, i64 %i208
  %i210 = load i32, ptr %i209, align 4
  %i211 = sub i32 %i210, 1
  %i212 = zext i16 %i207 to i64
  %i213 = getelementptr inbounds i32, ptr %arg25, i64 %i212
  store i32 %i211, ptr %i213, align 4
  %i214 = sub nsw i32 %.518, 1
  %i215 = sext i32 %i211 to i64
  %i216 = getelementptr inbounds i32, ptr %arg, i64 %i215
  store i32 %i214, ptr %i216, align 4
  %i217 = zext i16 %i207 to i32
  %i218 = ashr i32 %i217, 8
  %i219 = sub nsw i32 %.518, 2
  %i220 = sext i32 %i219 to i64
  %i221 = getelementptr inbounds i8, ptr %arg23, i64 %i220
  %i222 = load i8, ptr %i221, align 1
  %i223 = zext i8 %i222 to i32
  %i224 = shl i32 %i223, 8
  %i225 = or i32 %i218, %i224
  %i226 = trunc i32 %i225 to i16
  %i227 = zext i16 %i226 to i64
  %i228 = getelementptr inbounds i32, ptr %arg25, i64 %i227
  %i229 = load i32, ptr %i228, align 4
  %i230 = sub i32 %i229, 1
  %i231 = zext i16 %i226 to i64
  %i232 = getelementptr inbounds i32, ptr %arg25, i64 %i231
  store i32 %i230, ptr %i232, align 4
  %i233 = sub nsw i32 %.518, 2
  %i234 = sext i32 %i230 to i64
  %i235 = getelementptr inbounds i32, ptr %arg, i64 %i234
  store i32 %i233, ptr %i235, align 4
  %i236 = zext i16 %i226 to i32
  %i237 = ashr i32 %i236, 8
  %i238 = sub nsw i32 %.518, 3
  %i239 = sext i32 %i238 to i64
  %i240 = getelementptr inbounds i8, ptr %arg23, i64 %i239
  %i241 = load i8, ptr %i240, align 1
  %i242 = zext i8 %i241 to i32
  %i243 = shl i32 %i242, 8
  %i244 = or i32 %i237, %i243
  %i245 = trunc i32 %i244 to i16
  %i246 = zext i16 %i245 to i64
  %i247 = getelementptr inbounds i32, ptr %arg25, i64 %i246
  %i248 = load i32, ptr %i247, align 4
  %i249 = sub i32 %i248, 1
  %i250 = zext i16 %i245 to i64
  %i251 = getelementptr inbounds i32, ptr %arg25, i64 %i250
  store i32 %i249, ptr %i251, align 4
  %i252 = sub nsw i32 %.518, 3
  %i253 = sext i32 %i249 to i64
  %i254 = getelementptr inbounds i32, ptr %arg, i64 %i253
  store i32 %i252, ptr %i254, align 4
  %i256 = sub nsw i32 %.518, 4
  br label %bb178, !llvm.loop !31

bb258:                                            ; preds = %bb178, %bb260
  %.619 = phi i32 [ %i279, %bb260 ], [ %.518, %bb178 ]
  %.13 = phi i16 [ %i269, %bb260 ], [ %.02, %bb178 ]
  %i259 = icmp sge i32 %.619, 0
  br i1 %i259, label %bb260, label %bb281

bb260:                                            ; preds = %bb258
  %i261 = zext i16 %.13 to i32
  %i262 = ashr i32 %i261, 8
  %i263 = sext i32 %.619 to i64
  %i264 = getelementptr inbounds i8, ptr %arg23, i64 %i263
  %i265 = load i8, ptr %i264, align 1
  %i266 = zext i8 %i265 to i32
  %i267 = shl i32 %i266, 8
  %i268 = or i32 %i262, %i267
  %i269 = trunc i32 %i268 to i16
  %i270 = zext i16 %i269 to i64
  %i271 = getelementptr inbounds i32, ptr %arg25, i64 %i270
  %i272 = load i32, ptr %i271, align 4
  %i273 = sub i32 %i272, 1
  %i274 = zext i16 %i269 to i64
  %i275 = getelementptr inbounds i32, ptr %arg25, i64 %i274
  store i32 %i273, ptr %i275, align 4
  %i276 = sext i32 %i273 to i64
  %i277 = getelementptr inbounds i32, ptr %arg, i64 %i276
  store i32 %.619, ptr %i277, align 4
  %i279 = add nsw i32 %.619, -1
  br label %bb258, !llvm.loop !32

bb281:                                            ; preds = %bb258, %bb283
  %.720 = phi i32 [ %i289, %bb283 ], [ 0, %bb258 ]
  %i282 = icmp sle i32 %.720, 255
  br i1 %i282, label %bb283, label %bb291

bb283:                                            ; preds = %bb281
  %i284 = sext i32 %.720 to i64
  %i285 = getelementptr inbounds [256 x i8], ptr %i29, i64 0, i64 %i284
  store i8 0, ptr %i285, align 1
  %i286 = sext i32 %.720 to i64
  %i287 = getelementptr inbounds [256 x i32], ptr %i, i64 0, i64 %i286
  store i32 %.720, ptr %i287, align 4
  %i289 = add nsw i32 %.720, 1
  br label %bb281, !llvm.loop !33

bb291:                                            ; preds = %bb281, %bb291
  %.01 = phi i32 [ %i293, %bb291 ], [ 1, %bb281 ]
  %i292 = mul nsw i32 3, %.01
  %i293 = add nsw i32 %i292, 1
  %i295 = icmp sle i32 %i293, 256
  br i1 %i295, label %bb291, label %bb297, !llvm.loop !34

bb297:                                            ; preds = %bb291, %bb354
  %.1 = phi i32 [ %i298, %bb354 ], [ %i293, %bb291 ]
  %i298 = sdiv i32 %.1, 3
  br label %bb299

bb299:                                            ; preds = %bb348, %bb297
  %.821 = phi i32 [ %i298, %bb297 ], [ %i352, %bb348 ]
  %i300 = icmp sle i32 %.821, 255
  br i1 %i300, label %bb301, label %bb354

bb301:                                            ; preds = %bb299
  %i302 = sext i32 %.821 to i64
  %i303 = getelementptr inbounds [256 x i32], ptr %i, i64 0, i64 %i302
  %i304 = load i32, ptr %i303, align 4
  br label %bb305

bb305:                                            ; preds = %bb335, %bb301
  %.210 = phi i32 [ %.821, %bb301 ], [ %i342, %bb335 ]
  %i306 = sub nsw i32 %.210, %i298
  %i307 = sext i32 %i306 to i64
  %i308 = getelementptr inbounds [256 x i32], ptr %i, i64 0, i64 %i307
  %i309 = load i32, ptr %i308, align 4
  %i310 = add nsw i32 %i309, 1
  %i311 = shl i32 %i310, 8
  %i312 = sext i32 %i311 to i64
  %i313 = getelementptr inbounds i32, ptr %arg25, i64 %i312
  %i314 = load i32, ptr %i313, align 4
  %i315 = sub nsw i32 %.210, %i298
  %i316 = sext i32 %i315 to i64
  %i317 = getelementptr inbounds [256 x i32], ptr %i, i64 0, i64 %i316
  %i318 = load i32, ptr %i317, align 4
  %i319 = shl i32 %i318, 8
  %i320 = sext i32 %i319 to i64
  %i321 = getelementptr inbounds i32, ptr %arg25, i64 %i320
  %i322 = load i32, ptr %i321, align 4
  %i323 = sub i32 %i314, %i322
  %i324 = add nsw i32 %i304, 1
  %i325 = shl i32 %i324, 8
  %i326 = sext i32 %i325 to i64
  %i327 = getelementptr inbounds i32, ptr %arg25, i64 %i326
  %i328 = load i32, ptr %i327, align 4
  %i329 = shl i32 %i304, 8
  %i330 = sext i32 %i329 to i64
  %i331 = getelementptr inbounds i32, ptr %arg25, i64 %i330
  %i332 = load i32, ptr %i331, align 4
  %i333 = sub i32 %i328, %i332
  %i334 = icmp ugt i32 %i323, %i333
  br i1 %i334, label %bb335, label %bb348

bb335:                                            ; preds = %bb305
  %i336 = sub nsw i32 %.210, %i298
  %i337 = sext i32 %i336 to i64
  %i338 = getelementptr inbounds [256 x i32], ptr %i, i64 0, i64 %i337
  %i339 = load i32, ptr %i338, align 4
  %i340 = sext i32 %.210 to i64
  %i341 = getelementptr inbounds [256 x i32], ptr %i, i64 0, i64 %i340
  store i32 %i339, ptr %i341, align 4
  %i342 = sub nsw i32 %.210, %i298
  %i343 = sub nsw i32 %i298, 1
  %i344 = icmp sle i32 %i342, %i343
  br i1 %i344, label %bb348, label %bb305, !llvm.loop !35

bb348:                                            ; preds = %bb305, %bb335
  %.311 = phi i32 [ %i342, %bb335 ], [ %.210, %bb305 ]
  %i349 = sext i32 %.311 to i64
  %i350 = getelementptr inbounds [256 x i32], ptr %i, i64 0, i64 %i349
  store i32 %i304, ptr %i350, align 4
  %i352 = add nsw i32 %.821, 1
  br label %bb299, !llvm.loop !36

bb354:                                            ; preds = %bb299
  %i355 = icmp ne i32 %i298, 1
  br i1 %i355, label %bb297, label %bb357, !llvm.loop !37

bb357:                                            ; preds = %bb354, %bb600
  %.922 = phi i32 [ %i601, %bb600 ], [ 0, %bb354 ]
  %.04 = phi i32 [ %.15, %bb600 ], [ 0, %bb354 ]
  %i358 = icmp sle i32 %.922, 255
  br i1 %i358, label %bb359, label %bb602

bb359:                                            ; preds = %bb357
  %i360 = sext i32 %.922 to i64
  %i361 = getelementptr inbounds [256 x i32], ptr %i, i64 0, i64 %i360
  %i362 = load i32, ptr %i361, align 4
  br label %bb363

bb363:                                            ; preds = %bb409, %bb359
  %.412 = phi i32 [ 0, %bb359 ], [ %i410, %bb409 ]
  %.15 = phi i32 [ %.04, %bb359 ], [ %.4, %bb409 ]
  %i364 = icmp sle i32 %.412, 255
  br i1 %i364, label %bb365, label %bb411

bb365:                                            ; preds = %bb363
  %i366 = icmp ne i32 %.412, %i362
  br i1 %i366, label %bb367, label %bb409

bb367:                                            ; preds = %bb365
  %i368 = shl i32 %i362, 8
  %i369 = add nsw i32 %i368, %.412
  %i370 = sext i32 %i369 to i64
  %i371 = getelementptr inbounds i32, ptr %arg25, i64 %i370
  %i372 = load i32, ptr %i371, align 4
  %i373 = and i32 %i372, 2097152
  %i374 = icmp ne i32 %i373, 0
  br i1 %i374, label %bb403, label %bb375

bb375:                                            ; preds = %bb367
  %i376 = sext i32 %i369 to i64
  %i377 = getelementptr inbounds i32, ptr %arg25, i64 %i376
  %i378 = load i32, ptr %i377, align 4
  %i379 = and i32 %i378, -2097153
  %i380 = add nsw i32 %i369, 1
  %i381 = sext i32 %i380 to i64
  %i382 = getelementptr inbounds i32, ptr %arg25, i64 %i381
  %i383 = load i32, ptr %i382, align 4
  %i384 = and i32 %i383, -2097153
  %i385 = sub i32 %i384, 1
  %i386 = icmp sgt i32 %i385, %i379
  br i1 %i386, label %bb387, label %bb403

bb387:                                            ; preds = %bb375
  %i388 = icmp sge i32 %arg27, 4
  br i1 %i388, label %bb389, label %bb394

bb389:                                            ; preds = %bb387
  %i390 = load ptr, ptr @stderr, align 8
  %i391 = sub nsw i32 %i385, %i379
  %i392 = add nsw i32 %i391, 1
  %i393 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i390, ptr noundef @.str.7, i32 noundef %i362, i32 noundef %.412, i32 noundef %.15, i32 noundef %i392) #3
  br label %bb394

bb394:                                            ; preds = %bb389, %bb387
  call void @mainQSort3(ptr noundef %arg, ptr noundef %arg23, ptr noundef %arg24, i32 noundef %arg26, i32 noundef %i379, i32 noundef %i385, i32 noundef 2, ptr noundef %arg28)
  %i395 = sub nsw i32 %i385, %i379
  %i396 = add nsw i32 %i395, 1
  %i397 = add nsw i32 %.15, %i396
  %i398 = load i32, ptr %arg28, align 4
  %i399 = icmp slt i32 %i398, 0
  br i1 %i399, label %bb608, label %bb403

bb403:                                            ; preds = %bb375, %bb394, %bb367
  %.3 = phi i32 [ %.15, %bb367 ], [ %.15, %bb375 ], [ %i397, %bb394 ]
  %i404 = sext i32 %i369 to i64
  %i405 = getelementptr inbounds i32, ptr %arg25, i64 %i404
  %i406 = load i32, ptr %i405, align 4
  %i407 = or i32 %i406, 2097152
  store i32 %i407, ptr %i405, align 4
  br label %bb409

bb409:                                            ; preds = %bb365, %bb403
  %.4 = phi i32 [ %.3, %bb403 ], [ %.15, %bb365 ]
  %i410 = add nsw i32 %.412, 1
  br label %bb363, !llvm.loop !38

bb411:                                            ; preds = %bb363
  %i412 = sext i32 %i362 to i64
  %i413 = getelementptr inbounds [256 x i8], ptr %i29, i64 0, i64 %i412
  %i414 = load i8, ptr %i413, align 1
  %i415 = icmp ne i8 %i414, 0
  br i1 %i415, label %bb416, label %bb417

bb416:                                            ; preds = %bb411
  call void @BZ2_bz__AssertH__fail(i32 noundef 1006)
  br label %bb417

bb417:                                            ; preds = %bb416, %bb411
  br label %bb418

bb418:                                            ; preds = %bb420, %bb417
  %.5 = phi i32 [ 0, %bb417 ], [ %i440, %bb420 ]
  %i419 = icmp sle i32 %.5, 255
  br i1 %i419, label %bb420, label %bb441

bb420:                                            ; preds = %bb418
  %i421 = shl i32 %.5, 8
  %i422 = add nsw i32 %i421, %i362
  %i423 = sext i32 %i422 to i64
  %i424 = getelementptr inbounds i32, ptr %arg25, i64 %i423
  %i425 = load i32, ptr %i424, align 4
  %i426 = and i32 %i425, -2097153
  %i427 = sext i32 %.5 to i64
  %i428 = getelementptr inbounds [256 x i32], ptr %i30, i64 0, i64 %i427
  store i32 %i426, ptr %i428, align 4
  %i429 = shl i32 %.5, 8
  %i430 = add nsw i32 %i429, %i362
  %i431 = add nsw i32 %i430, 1
  %i432 = sext i32 %i431 to i64
  %i433 = getelementptr inbounds i32, ptr %arg25, i64 %i432
  %i434 = load i32, ptr %i433, align 4
  %i435 = and i32 %i434, -2097153
  %i436 = sub i32 %i435, 1
  %i437 = sext i32 %.5 to i64
  %i438 = getelementptr inbounds [256 x i32], ptr %i31, i64 0, i64 %i437
  store i32 %i436, ptr %i438, align 4
  %i440 = add nsw i32 %.5, 1
  br label %bb418, !llvm.loop !39

bb441:                                            ; preds = %bb418
  %i442 = shl i32 %i362, 8
  %i443 = sext i32 %i442 to i64
  %i444 = getelementptr inbounds i32, ptr %arg25, i64 %i443
  %i445 = load i32, ptr %i444, align 4
  %i446 = and i32 %i445, -2097153
  br label %bb447

bb447:                                            ; preds = %bb476, %bb441
  %.6 = phi i32 [ %i446, %bb441 ], [ %i477, %bb476 ]
  %i448 = sext i32 %i362 to i64
  %i449 = getelementptr inbounds [256 x i32], ptr %i30, i64 0, i64 %i448
  %i450 = load i32, ptr %i449, align 4
  %i451 = icmp slt i32 %.6, %i450
  br i1 %i451, label %bb452, label %bb478

bb452:                                            ; preds = %bb447
  %i453 = sext i32 %.6 to i64
  %i454 = getelementptr inbounds i32, ptr %arg, i64 %i453
  %i455 = load i32, ptr %i454, align 4
  %i456 = sub i32 %i455, 1
  %i457 = icmp slt i32 %i456, 0
  %i459 = add nsw i32 %i456, %arg26
  %spec.select = select i1 %i457, i32 %i459, i32 %i456
  %i461 = sext i32 %spec.select to i64
  %i462 = getelementptr inbounds i8, ptr %arg23, i64 %i461
  %i463 = load i8, ptr %i462, align 1
  %i464 = zext i8 %i463 to i64
  %i465 = getelementptr inbounds [256 x i8], ptr %i29, i64 0, i64 %i464
  %i466 = load i8, ptr %i465, align 1
  %i467 = icmp ne i8 %i466, 0
  br i1 %i467, label %bb476, label %bb468

bb468:                                            ; preds = %bb452
  %i469 = zext i8 %i463 to i64
  %i470 = getelementptr inbounds [256 x i32], ptr %i30, i64 0, i64 %i469
  %i471 = load i32, ptr %i470, align 4
  %i472 = add nsw i32 %i471, 1
  store i32 %i472, ptr %i470, align 4
  %i473 = sext i32 %i471 to i64
  %i474 = getelementptr inbounds i32, ptr %arg, i64 %i473
  store i32 %spec.select, ptr %i474, align 4
  br label %bb476

bb476:                                            ; preds = %bb452, %bb468
  %i477 = add nsw i32 %.6, 1
  br label %bb447, !llvm.loop !40

bb478:                                            ; preds = %bb447
  %i479 = add nsw i32 %i362, 1
  %i480 = shl i32 %i479, 8
  %i481 = sext i32 %i480 to i64
  %i482 = getelementptr inbounds i32, ptr %arg25, i64 %i481
  %i483 = load i32, ptr %i482, align 4
  %i484 = and i32 %i483, -2097153
  %i485 = sub i32 %i484, 1
  br label %bb486

bb486:                                            ; preds = %bb515, %bb478
  %.7 = phi i32 [ %i485, %bb478 ], [ %i516, %bb515 ]
  %i487 = sext i32 %i362 to i64
  %i488 = getelementptr inbounds [256 x i32], ptr %i31, i64 0, i64 %i487
  %i489 = load i32, ptr %i488, align 4
  %i490 = icmp sgt i32 %.7, %i489
  br i1 %i490, label %bb491, label %bb517

bb491:                                            ; preds = %bb486
  %i492 = sext i32 %.7 to i64
  %i493 = getelementptr inbounds i32, ptr %arg, i64 %i492
  %i494 = load i32, ptr %i493, align 4
  %i495 = sub i32 %i494, 1
  %i496 = icmp slt i32 %i495, 0
  %i498 = add nsw i32 %i495, %arg26
  %spec.select609 = select i1 %i496, i32 %i498, i32 %i495
  %i500 = sext i32 %spec.select609 to i64
  %i501 = getelementptr inbounds i8, ptr %arg23, i64 %i500
  %i502 = load i8, ptr %i501, align 1
  %i503 = zext i8 %i502 to i64
  %i504 = getelementptr inbounds [256 x i8], ptr %i29, i64 0, i64 %i503
  %i505 = load i8, ptr %i504, align 1
  %i506 = icmp ne i8 %i505, 0
  br i1 %i506, label %bb515, label %bb507

bb507:                                            ; preds = %bb491
  %i508 = zext i8 %i502 to i64
  %i509 = getelementptr inbounds [256 x i32], ptr %i31, i64 0, i64 %i508
  %i510 = load i32, ptr %i509, align 4
  %i511 = add nsw i32 %i510, -1
  store i32 %i511, ptr %i509, align 4
  %i512 = sext i32 %i510 to i64
  %i513 = getelementptr inbounds i32, ptr %arg, i64 %i512
  store i32 %spec.select609, ptr %i513, align 4
  br label %bb515

bb515:                                            ; preds = %bb491, %bb507
  %i516 = add nsw i32 %.7, -1
  br label %bb486, !llvm.loop !41

bb517:                                            ; preds = %bb486
  %i518 = sext i32 %i362 to i64
  %i519 = getelementptr inbounds [256 x i32], ptr %i30, i64 0, i64 %i518
  %i520 = load i32, ptr %i519, align 4
  %i521 = sub nsw i32 %i520, 1
  %i522 = sext i32 %i362 to i64
  %i523 = getelementptr inbounds [256 x i32], ptr %i31, i64 0, i64 %i522
  %i524 = load i32, ptr %i523, align 4
  %i525 = icmp eq i32 %i521, %i524
  br i1 %i525, label %bb538, label %bb526

bb526:                                            ; preds = %bb517
  %i527 = sext i32 %i362 to i64
  %i528 = getelementptr inbounds [256 x i32], ptr %i30, i64 0, i64 %i527
  %i529 = load i32, ptr %i528, align 4
  %i530 = icmp eq i32 %i529, 0
  br i1 %i530, label %bb531, label %bb537

bb531:                                            ; preds = %bb526
  %i532 = sext i32 %i362 to i64
  %i533 = getelementptr inbounds [256 x i32], ptr %i31, i64 0, i64 %i532
  %i534 = load i32, ptr %i533, align 4
  %i535 = sub nsw i32 %arg26, 1
  %i536 = icmp eq i32 %i534, %i535
  br i1 %i536, label %bb538, label %bb537

bb537:                                            ; preds = %bb531, %bb526
  call void @BZ2_bz__AssertH__fail(i32 noundef 1007)
  br label %bb538

bb538:                                            ; preds = %bb537, %bb531, %bb517
  br label %bb539

bb539:                                            ; preds = %bb541, %bb538
  %.8 = phi i32 [ 0, %bb538 ], [ %i549, %bb541 ]
  %i540 = icmp sle i32 %.8, 255
  br i1 %i540, label %bb541, label %bb550

bb541:                                            ; preds = %bb539
  %i542 = shl i32 %.8, 8
  %i543 = add nsw i32 %i542, %i362
  %i544 = sext i32 %i543 to i64
  %i545 = getelementptr inbounds i32, ptr %arg25, i64 %i544
  %i546 = load i32, ptr %i545, align 4
  %i547 = or i32 %i546, 2097152
  store i32 %i547, ptr %i545, align 4
  %i549 = add nsw i32 %.8, 1
  br label %bb539, !llvm.loop !42

bb550:                                            ; preds = %bb539
  %i551 = sext i32 %i362 to i64
  %i552 = getelementptr inbounds [256 x i8], ptr %i29, i64 0, i64 %i551
  store i8 1, ptr %i552, align 1
  %i553 = icmp slt i32 %.922, 255
  br i1 %i553, label %bb554, label %bb600

bb554:                                            ; preds = %bb550
  %i555 = shl i32 %i362, 8
  %i556 = sext i32 %i555 to i64
  %i557 = getelementptr inbounds i32, ptr %arg25, i64 %i556
  %i558 = load i32, ptr %i557, align 4
  %i559 = and i32 %i558, -2097153
  %i560 = add nsw i32 %i362, 1
  %i561 = shl i32 %i560, 8
  %i562 = sext i32 %i561 to i64
  %i563 = getelementptr inbounds i32, ptr %arg25, i64 %i562
  %i564 = load i32, ptr %i563, align 4
  %i565 = and i32 %i564, -2097153
  %i566 = sub i32 %i565, %i559
  br label %bb567

bb567:                                            ; preds = %bb570, %bb554
  %.0 = phi i32 [ 0, %bb554 ], [ %i571, %bb570 ]
  %i568 = ashr i32 %i566, %.0
  %i569 = icmp sgt i32 %i568, 65534
  br i1 %i569, label %bb570, label %bb572

bb570:                                            ; preds = %bb567
  %i571 = add nsw i32 %.0, 1
  br label %bb567, !llvm.loop !43

bb572:                                            ; preds = %bb567
  %i573 = sub nsw i32 %i566, 1
  br label %bb574

bb574:                                            ; preds = %bb591, %bb572
  %.9 = phi i32 [ %i573, %bb572 ], [ %i592, %bb591 ]
  %i575 = icmp sge i32 %.9, 0
  br i1 %i575, label %bb576, label %bb593

bb576:                                            ; preds = %bb574
  %i577 = add nsw i32 %i559, %.9
  %i578 = sext i32 %i577 to i64
  %i579 = getelementptr inbounds i32, ptr %arg, i64 %i578
  %i580 = load i32, ptr %i579, align 4
  %i581 = ashr i32 %.9, %.0
  %i582 = trunc i32 %i581 to i16
  %i583 = sext i32 %i580 to i64
  %i584 = getelementptr inbounds i16, ptr %arg24, i64 %i583
  store i16 %i582, ptr %i584, align 2
  %i585 = icmp slt i32 %i580, 34
  br i1 %i585, label %bb586, label %bb591

bb586:                                            ; preds = %bb576
  %i587 = add nsw i32 %i580, %arg26
  %i588 = sext i32 %i587 to i64
  %i589 = getelementptr inbounds i16, ptr %arg24, i64 %i588
  store i16 %i582, ptr %i589, align 2
  br label %bb591

bb591:                                            ; preds = %bb576, %bb586
  %i592 = add nsw i32 %.9, -1
  br label %bb574, !llvm.loop !44

bb593:                                            ; preds = %bb574
  %i594 = sub nsw i32 %i566, 1
  %i595 = ashr i32 %i594, %.0
  %i596 = icmp sle i32 %i595, 65535
  br i1 %i596, label %bb600, label %bb597

bb597:                                            ; preds = %bb593
  call void @BZ2_bz__AssertH__fail(i32 noundef 1002)
  br label %bb600

bb600:                                            ; preds = %bb550, %bb597, %bb593
  %i601 = add nsw i32 %.922, 1
  br label %bb357, !llvm.loop !45

bb602:                                            ; preds = %bb357
  %i603 = icmp sge i32 %arg27, 4
  br i1 %i603, label %bb604, label %bb608

bb604:                                            ; preds = %bb602
  %i605 = load ptr, ptr @stderr, align 8
  %i606 = sub nsw i32 %arg26, %.04
  %i607 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i605, ptr noundef @.str.8, i32 noundef %arg26, i32 noundef %.04, i32 noundef %i606) #3
  br label %bb608

bb608:                                            ; preds = %bb394, %bb604, %bb602
  ret void
}

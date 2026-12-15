; BZ2_hbMakeCodeLengths (huffman.c:63-148), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define dso_local void @BZ2_hbMakeCodeLengths(ptr noundef %arg, ptr noundef %arg14, i32 noundef %arg15, i32 noundef %arg16) #0 {
bb:
  %i = alloca [260 x i32], align 16
  %i17 = alloca [516 x i32], align 16
  %i18 = alloca [516 x i32], align 16
  br label %bb19

bb19:                                             ; preds = %bb31, %bb
  %.08 = phi i32 [ 0, %bb ], [ %i38, %bb31 ]
  %i20 = icmp slt i32 %.08, %arg15
  br i1 %i20, label %bb21, label %bb40

bb21:                                             ; preds = %bb19
  %i22 = sext i32 %.08 to i64
  %i23 = getelementptr inbounds i32, ptr %arg14, i64 %i22
  %i24 = load i32, ptr %i23, align 4
  %i25 = icmp eq i32 %i24, 0
  br i1 %i25, label %bb31, label %bb27

bb27:                                             ; preds = %bb21
  %i28 = sext i32 %.08 to i64
  %i29 = getelementptr inbounds i32, ptr %arg14, i64 %i28
  %i30 = load i32, ptr %i29, align 4
  br label %bb31

bb31:                                             ; preds = %bb21, %bb27
  %i32 = phi i32 [ %i30, %bb27 ], [ 1, %bb21 ]
  %i33 = shl i32 %i32, 8
  %i34 = add nsw i32 %.08, 1
  %i35 = sext i32 %i34 to i64
  %i36 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i35
  store i32 %i33, ptr %i36, align 4
  %i38 = add nsw i32 %.08, 1
  br label %bb19, !llvm.loop !6

bb40:                                             ; preds = %bb296, %bb19
  %i41 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 0
  store i32 0, ptr %i41, align 16
  %i42 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 0
  store i32 0, ptr %i42, align 16
  %i43 = getelementptr inbounds [516 x i32], ptr %i18, i64 0, i64 0
  store i32 -2, ptr %i43, align 16
  br label %bb44

bb44:                                             ; preds = %bb75, %bb40
  %.19 = phi i32 [ 1, %bb40 ], [ %i79, %bb75 ]
  %.05 = phi i32 [ 0, %bb40 ], [ %i49, %bb75 ]
  %i45 = icmp sle i32 %.19, %arg15
  br i1 %i45, label %bb46, label %bb80

bb46:                                             ; preds = %bb44
  %i47 = sext i32 %.19 to i64
  %i48 = getelementptr inbounds [516 x i32], ptr %i18, i64 0, i64 %i47
  store i32 -1, ptr %i48, align 4
  %i49 = add nsw i32 %.05, 1
  %i50 = sext i32 %i49 to i64
  %i51 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i50
  store i32 %.19, ptr %i51, align 4
  %i52 = sext i32 %i49 to i64
  %i53 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i52
  %i54 = load i32, ptr %i53, align 4
  br label %bb55

bb55:                                             ; preds = %bb67, %bb46
  %.07 = phi i32 [ %i49, %bb46 ], [ %i74, %bb67 ]
  %i56 = sext i32 %i54 to i64
  %i57 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i56
  %i58 = load i32, ptr %i57, align 4
  %i59 = ashr i32 %.07, 1
  %i60 = sext i32 %i59 to i64
  %i61 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i60
  %i62 = load i32, ptr %i61, align 4
  %i63 = sext i32 %i62 to i64
  %i64 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i63
  %i65 = load i32, ptr %i64, align 4
  %i66 = icmp slt i32 %i58, %i65
  br i1 %i66, label %bb67, label %bb75

bb67:                                             ; preds = %bb55
  %i68 = ashr i32 %.07, 1
  %i69 = sext i32 %i68 to i64
  %i70 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i69
  %i71 = load i32, ptr %i70, align 4
  %i72 = sext i32 %.07 to i64
  %i73 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i72
  store i32 %i71, ptr %i73, align 4
  %i74 = ashr i32 %.07, 1
  br label %bb55, !llvm.loop !8

bb75:                                             ; preds = %bb55
  %i76 = sext i32 %.07 to i64
  %i77 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i76
  store i32 %i54, ptr %i77, align 4
  %i79 = add nsw i32 %.19, 1
  br label %bb44, !llvm.loop !9

bb80:                                             ; preds = %bb44
  %i81 = icmp slt i32 %.05, 260
  br i1 %i81, label %bb83, label %bb82

bb82:                                             ; preds = %bb80
  call void @BZ2_bz__AssertH__fail(i32 noundef 2001)
  br label %bb83

bb83:                                             ; preds = %bb82, %bb80
  br label %bb84

bb84:                                             ; preds = %bb262, %bb83
  %.1 = phi i32 [ %.05, %bb83 ], [ %i236, %bb262 ]
  %.04 = phi i32 [ %arg15, %bb83 ], [ %i195, %bb262 ]
  %i85 = icmp sgt i32 %.1, 1
  br i1 %i85, label %bb86, label %bb265

bb86:                                             ; preds = %bb84
  %i87 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 1
  %i88 = load i32, ptr %i87, align 4
  %i89 = sext i32 %.1 to i64
  %i90 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i89
  %i91 = load i32, ptr %i90, align 4
  %i92 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 1
  store i32 %i91, ptr %i92, align 4
  %i93 = add nsw i32 %.1, -1
  %i94 = sext i32 1 to i64
  %i95 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i94
  %i96 = load i32, ptr %i95, align 4
  br label %bb97

bb97:                                             ; preds = %bb132, %bb86
  %.06 = phi i32 [ 1, %bb86 ], [ %.03, %bb132 ]
  %i98 = shl i32 %.06, 1
  %i99 = icmp sgt i32 %i98, %i93
  br i1 %i99, label %bb138, label %bb101

bb101:                                            ; preds = %bb97
  %i102 = icmp slt i32 %i98, %i93
  br i1 %i102, label %bb103, label %bb120

bb103:                                            ; preds = %bb101
  %i104 = add nsw i32 %i98, 1
  %i105 = sext i32 %i104 to i64
  %i106 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i105
  %i107 = load i32, ptr %i106, align 4
  %i108 = sext i32 %i107 to i64
  %i109 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i108
  %i110 = load i32, ptr %i109, align 4
  %i111 = sext i32 %i98 to i64
  %i112 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i111
  %i113 = load i32, ptr %i112, align 4
  %i114 = sext i32 %i113 to i64
  %i115 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i114
  %i116 = load i32, ptr %i115, align 4
  %i117 = icmp slt i32 %i110, %i116
  %i119 = add nsw i32 %i98, 1
  %spec.select = select i1 %i117, i32 %i119, i32 %i98
  br label %bb120

bb120:                                            ; preds = %bb103, %bb101
  %.03 = phi i32 [ %i98, %bb101 ], [ %spec.select, %bb103 ]
  %i121 = sext i32 %i96 to i64
  %i122 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i121
  %i123 = load i32, ptr %i122, align 4
  %i124 = sext i32 %.03 to i64
  %i125 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i124
  %i126 = load i32, ptr %i125, align 4
  %i127 = sext i32 %i126 to i64
  %i128 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i127
  %i129 = load i32, ptr %i128, align 4
  %i130 = icmp slt i32 %i123, %i129
  br i1 %i130, label %bb138, label %bb132

bb132:                                            ; preds = %bb120
  %i133 = sext i32 %.03 to i64
  %i134 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i133
  %i135 = load i32, ptr %i134, align 4
  %i136 = sext i32 %.06 to i64
  %i137 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i136
  store i32 %i135, ptr %i137, align 4
  br label %bb97

bb138:                                            ; preds = %bb120, %bb97
  %i139 = sext i32 %.06 to i64
  %i140 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i139
  store i32 %i96, ptr %i140, align 4
  %i141 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 1
  %i142 = load i32, ptr %i141, align 4
  %i143 = sext i32 %i93 to i64
  %i144 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i143
  %i145 = load i32, ptr %i144, align 4
  %i146 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 1
  store i32 %i145, ptr %i146, align 4
  %i147 = add nsw i32 %i93, -1
  %i148 = sext i32 1 to i64
  %i149 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i148
  %i150 = load i32, ptr %i149, align 4
  br label %bb151

bb151:                                            ; preds = %bb186, %bb138
  %.02 = phi i32 [ 1, %bb138 ], [ %.01, %bb186 ]
  %i152 = shl i32 %.02, 1
  %i153 = icmp sgt i32 %i152, %i147
  br i1 %i153, label %bb192, label %bb155

bb155:                                            ; preds = %bb151
  %i156 = icmp slt i32 %i152, %i147
  br i1 %i156, label %bb157, label %bb174

bb157:                                            ; preds = %bb155
  %i158 = add nsw i32 %i152, 1
  %i159 = sext i32 %i158 to i64
  %i160 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i159
  %i161 = load i32, ptr %i160, align 4
  %i162 = sext i32 %i161 to i64
  %i163 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i162
  %i164 = load i32, ptr %i163, align 4
  %i165 = sext i32 %i152 to i64
  %i166 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i165
  %i167 = load i32, ptr %i166, align 4
  %i168 = sext i32 %i167 to i64
  %i169 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i168
  %i170 = load i32, ptr %i169, align 4
  %i171 = icmp slt i32 %i164, %i170
  %i173 = add nsw i32 %i152, 1
  %spec.select312 = select i1 %i171, i32 %i173, i32 %i152
  br label %bb174

bb174:                                            ; preds = %bb157, %bb155
  %.01 = phi i32 [ %i152, %bb155 ], [ %spec.select312, %bb157 ]
  %i175 = sext i32 %i150 to i64
  %i176 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i175
  %i177 = load i32, ptr %i176, align 4
  %i178 = sext i32 %.01 to i64
  %i179 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i178
  %i180 = load i32, ptr %i179, align 4
  %i181 = sext i32 %i180 to i64
  %i182 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i181
  %i183 = load i32, ptr %i182, align 4
  %i184 = icmp slt i32 %i177, %i183
  br i1 %i184, label %bb192, label %bb186

bb186:                                            ; preds = %bb174
  %i187 = sext i32 %.01 to i64
  %i188 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i187
  %i189 = load i32, ptr %i188, align 4
  %i190 = sext i32 %.02 to i64
  %i191 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i190
  store i32 %i189, ptr %i191, align 4
  br label %bb151

bb192:                                            ; preds = %bb174, %bb151
  %i193 = sext i32 %.02 to i64
  %i194 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i193
  store i32 %i150, ptr %i194, align 4
  %i195 = add nsw i32 %.04, 1
  %i196 = sext i32 %i142 to i64
  %i197 = getelementptr inbounds [516 x i32], ptr %i18, i64 0, i64 %i196
  store i32 %i195, ptr %i197, align 4
  %i198 = sext i32 %i88 to i64
  %i199 = getelementptr inbounds [516 x i32], ptr %i18, i64 0, i64 %i198
  store i32 %i195, ptr %i199, align 4
  %i200 = sext i32 %i88 to i64
  %i201 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i200
  %i202 = load i32, ptr %i201, align 4
  %i203 = and i32 %i202, -256
  %i204 = sext i32 %i142 to i64
  %i205 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i204
  %i206 = load i32, ptr %i205, align 4
  %i207 = and i32 %i206, -256
  %i208 = add i32 %i203, %i207
  %i209 = sext i32 %i88 to i64
  %i210 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i209
  %i211 = load i32, ptr %i210, align 4
  %i212 = and i32 %i211, 255
  %i213 = sext i32 %i142 to i64
  %i214 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i213
  %i215 = load i32, ptr %i214, align 4
  %i216 = and i32 %i215, 255
  %i217 = icmp sgt i32 %i212, %i216
  br i1 %i217, label %bb218, label %bb223

bb218:                                            ; preds = %bb192
  %i219 = sext i32 %i88 to i64
  %i220 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i219
  %i221 = load i32, ptr %i220, align 4
  %i222 = and i32 %i221, 255
  br label %bb228

bb223:                                            ; preds = %bb192
  %i224 = sext i32 %i142 to i64
  %i225 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i224
  %i226 = load i32, ptr %i225, align 4
  %i227 = and i32 %i226, 255
  br label %bb228

bb228:                                            ; preds = %bb223, %bb218
  %i229 = phi i32 [ %i222, %bb218 ], [ %i227, %bb223 ]
  %i230 = add nsw i32 1, %i229
  %i231 = or i32 %i208, %i230
  %i232 = sext i32 %i195 to i64
  %i233 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i232
  store i32 %i231, ptr %i233, align 4
  %i234 = sext i32 %i195 to i64
  %i235 = getelementptr inbounds [516 x i32], ptr %i18, i64 0, i64 %i234
  store i32 -1, ptr %i235, align 4
  %i236 = add nsw i32 %i147, 1
  %i237 = sext i32 %i236 to i64
  %i238 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i237
  store i32 %i195, ptr %i238, align 4
  %i239 = sext i32 %i236 to i64
  %i240 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i239
  %i241 = load i32, ptr %i240, align 4
  br label %bb242

bb242:                                            ; preds = %bb254, %bb228
  %.0 = phi i32 [ %i236, %bb228 ], [ %i261, %bb254 ]
  %i243 = sext i32 %i241 to i64
  %i244 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i243
  %i245 = load i32, ptr %i244, align 4
  %i246 = ashr i32 %.0, 1
  %i247 = sext i32 %i246 to i64
  %i248 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i247
  %i249 = load i32, ptr %i248, align 4
  %i250 = sext i32 %i249 to i64
  %i251 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i250
  %i252 = load i32, ptr %i251, align 4
  %i253 = icmp slt i32 %i245, %i252
  br i1 %i253, label %bb254, label %bb262

bb254:                                            ; preds = %bb242
  %i255 = ashr i32 %.0, 1
  %i256 = sext i32 %i255 to i64
  %i257 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i256
  %i258 = load i32, ptr %i257, align 4
  %i259 = sext i32 %.0 to i64
  %i260 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i259
  store i32 %i258, ptr %i260, align 4
  %i261 = ashr i32 %.0, 1
  br label %bb242, !llvm.loop !10

bb262:                                            ; preds = %bb242
  %i263 = sext i32 %.0 to i64
  %i264 = getelementptr inbounds [260 x i32], ptr %i, i64 0, i64 %i263
  store i32 %i241, ptr %i264, align 4
  br label %bb84, !llvm.loop !11

bb265:                                            ; preds = %bb84
  %i266 = icmp slt i32 %.04, 516
  br i1 %i266, label %bb268, label %bb267

bb267:                                            ; preds = %bb265
  call void @BZ2_bz__AssertH__fail(i32 noundef 2002)
  br label %bb268

bb268:                                            ; preds = %bb267, %bb265
  br label %bb269

bb269:                                            ; preds = %bb282, %bb268
  %.012 = phi i8 [ 0, %bb268 ], [ %spec.select313, %bb282 ]
  %.2 = phi i32 [ 1, %bb268 ], [ %i291, %bb282 ]
  %i270 = icmp sle i32 %.2, %arg15
  br i1 %i270, label %bb272, label %bb292

bb272:                                            ; preds = %bb269, %bb277
  %.011 = phi i32 [ %i280, %bb277 ], [ %.2, %bb269 ]
  %.010 = phi i32 [ %i281, %bb277 ], [ 0, %bb269 ]
  %i273 = sext i32 %.011 to i64
  %i274 = getelementptr inbounds [516 x i32], ptr %i18, i64 0, i64 %i273
  %i275 = load i32, ptr %i274, align 4
  %i276 = icmp sge i32 %i275, 0
  br i1 %i276, label %bb277, label %bb282

bb277:                                            ; preds = %bb272
  %i278 = sext i32 %.011 to i64
  %i279 = getelementptr inbounds [516 x i32], ptr %i18, i64 0, i64 %i278
  %i280 = load i32, ptr %i279, align 4
  %i281 = add nsw i32 %.010, 1
  br label %bb272, !llvm.loop !12

bb282:                                            ; preds = %bb272
  %i283 = trunc i32 %.010 to i8
  %i284 = sub nsw i32 %.2, 1
  %i285 = sext i32 %i284 to i64
  %i286 = getelementptr inbounds i8, ptr %arg, i64 %i285
  store i8 %i283, ptr %i286, align 1
  %i287 = icmp sgt i32 %.010, %arg16
  %spec.select313 = select i1 %i287, i8 1, i8 %.012
  %i291 = add nsw i32 %.2, 1
  br label %bb269, !llvm.loop !13

bb292:                                            ; preds = %bb269
  %i293 = icmp ne i8 %.012, 0
  br i1 %i293, label %bb296, label %bb311

bb296:                                            ; preds = %bb292, %bb298
  %.3 = phi i32 [ %i309, %bb298 ], [ 1, %bb292 ]
  %i297 = icmp sle i32 %.3, %arg15
  br i1 %i297, label %bb298, label %bb40

bb298:                                            ; preds = %bb296
  %i299 = sext i32 %.3 to i64
  %i300 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i299
  %i301 = load i32, ptr %i300, align 4
  %i302 = ashr i32 %i301, 8
  %i303 = sdiv i32 %i302, 2
  %i304 = add nsw i32 1, %i303
  %i305 = shl i32 %i304, 8
  %i306 = sext i32 %.3 to i64
  %i307 = getelementptr inbounds [516 x i32], ptr %i17, i64 0, i64 %i306
  store i32 %i305, ptr %i307, align 4
  %i309 = add nsw i32 %.3, 1
  br label %bb296, !llvm.loop !14

bb311:                                            ; preds = %bb292
  ret void
}

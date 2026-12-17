; fallbackQSort3 (blocksort.c:92-180), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define internal void @fallbackQSort3(ptr noundef %arg, ptr noundef %arg18, i32 noundef %arg19, i32 noundef %arg20) #0 {
bb:
  %i = alloca [100 x i32], align 16
  %i21 = alloca [100 x i32], align 16
  %i22 = sext i32 0 to i64
  %i23 = getelementptr inbounds [100 x i32], ptr %i, i64 0, i64 %i22
  store i32 %arg19, ptr %i23, align 4
  %i24 = sext i32 0 to i64
  %i25 = getelementptr inbounds [100 x i32], ptr %i21, i64 0, i64 %i24
  store i32 %arg20, ptr %i25, align 4
  %i26 = add nsw i32 0, 1
  br label %bb27

bb27:                                             ; preds = %bb154, %bb244, %bb42, %bb
  %.017 = phi i32 [ 0, %bb ], [ %.017, %bb42 ], [ %i46, %bb244 ], [ %i46, %bb154 ]
  %.011 = phi i32 [ %i26, %bb ], [ %i33, %bb42 ], [ %.112, %bb244 ], [ %i33, %bb154 ]
  %i28 = icmp sgt i32 %.011, 0
  br i1 %i28, label %bb29, label %bb245

bb29:                                             ; preds = %bb27
  %i30 = icmp slt i32 %.011, 99
  br i1 %i30, label %bb32, label %bb31

bb31:                                             ; preds = %bb29
  call void @BZ2_bz__AssertH__fail(i32 noundef 1004)
  br label %bb32

bb32:                                             ; preds = %bb31, %bb29
  %i33 = add nsw i32 %.011, -1
  %i34 = sext i32 %i33 to i64
  %i35 = getelementptr inbounds [100 x i32], ptr %i, i64 0, i64 %i34
  %i36 = load i32, ptr %i35, align 4
  %i37 = sext i32 %i33 to i64
  %i38 = getelementptr inbounds [100 x i32], ptr %i21, i64 0, i64 %i37
  %i39 = load i32, ptr %i38, align 4
  %i40 = sub nsw i32 %i39, %i36
  %i41 = icmp slt i32 %i40, 10
  br i1 %i41, label %bb42, label %bb43

bb42:                                             ; preds = %bb32
  call void @fallbackSimpleSort(ptr noundef %arg, ptr noundef %arg18, i32 noundef %i36, i32 noundef %i39)
  br label %bb27, !llvm.loop !46

bb43:                                             ; preds = %bb32
  %i44 = mul i32 %.017, 7621
  %i45 = add i32 %i44, 1
  %i46 = urem i32 %i45, 32768
  %i47 = urem i32 %i46, 3
  switch i32 %i47, label %bb67 [
    i32 0, label %bb49
    i32 1, label %bb58
  ]

bb49:                                             ; preds = %bb43
  %i50 = sext i32 %i36 to i64
  %i51 = getelementptr inbounds i32, ptr %arg, i64 %i50
  %i52 = load i32, ptr %i51, align 4
  %i53 = zext i32 %i52 to i64
  %i54 = getelementptr inbounds i32, ptr %arg18, i64 %i53
  %i55 = load i32, ptr %i54, align 4
  br label %bb75

bb58:                                             ; preds = %bb43
  %i59 = add nsw i32 %i36, %i39
  %i60 = ashr i32 %i59, 1
  %i61 = sext i32 %i60 to i64
  %i62 = getelementptr inbounds i32, ptr %arg, i64 %i61
  %i63 = load i32, ptr %i62, align 4
  %i64 = zext i32 %i63 to i64
  %i65 = getelementptr inbounds i32, ptr %arg18, i64 %i64
  %i66 = load i32, ptr %i65, align 4
  br label %bb75

bb67:                                             ; preds = %bb43
  %i68 = sext i32 %i39 to i64
  %i69 = getelementptr inbounds i32, ptr %arg, i64 %i68
  %i70 = load i32, ptr %i69, align 4
  %i71 = zext i32 %i70 to i64
  %i72 = getelementptr inbounds i32, ptr %arg18, i64 %i71
  %i73 = load i32, ptr %i72, align 4
  br label %bb75

bb75:                                             ; preds = %bb58, %bb67, %bb49
  %.116 = phi i32 [ %i55, %bb49 ], [ %i66, %bb58 ], [ %i73, %bb67 ]
  br label %bb76

bb76:                                             ; preds = %bb141, %bb75
  %.09 = phi i32 [ %i39, %bb75 ], [ %.110, %bb141 ]
  %.07 = phi i32 [ %i36, %bb75 ], [ %.18, %bb141 ]
  %.05 = phi i32 [ %i39, %bb75 ], [ %i153, %bb141 ]
  %.04 = phi i32 [ %i36, %bb75 ], [ %i152, %bb141 ]
  br label %bb77

bb77:                                             ; preds = %bb105, %bb89, %bb76
  %.18 = phi i32 [ %.07, %bb76 ], [ %i100, %bb89 ], [ %.18, %bb105 ]
  %.1 = phi i32 [ %.04, %bb76 ], [ %i101, %bb89 ], [ %i106, %bb105 ]
  %i78 = icmp sgt i32 %.1, %.05
  br i1 %i78, label %bb107, label %bb80

bb80:                                             ; preds = %bb77
  %i81 = sext i32 %.1 to i64
  %i82 = getelementptr inbounds i32, ptr %arg, i64 %i81
  %i83 = load i32, ptr %i82, align 4
  %i84 = zext i32 %i83 to i64
  %i85 = getelementptr inbounds i32, ptr %arg18, i64 %i84
  %i86 = load i32, ptr %i85, align 4
  %i87 = sub nsw i32 %i86, %.116
  %i88 = icmp eq i32 %i87, 0
  br i1 %i88, label %bb89, label %bb102

bb89:                                             ; preds = %bb80
  %i90 = sext i32 %.1 to i64
  %i91 = getelementptr inbounds i32, ptr %arg, i64 %i90
  %i92 = load i32, ptr %i91, align 4
  %i93 = sext i32 %.18 to i64
  %i94 = getelementptr inbounds i32, ptr %arg, i64 %i93
  %i95 = load i32, ptr %i94, align 4
  %i96 = sext i32 %.1 to i64
  %i97 = getelementptr inbounds i32, ptr %arg, i64 %i96
  store i32 %i95, ptr %i97, align 4
  %i98 = sext i32 %.18 to i64
  %i99 = getelementptr inbounds i32, ptr %arg, i64 %i98
  store i32 %i92, ptr %i99, align 4
  %i100 = add nsw i32 %.18, 1
  %i101 = add nsw i32 %.1, 1
  br label %bb77

bb102:                                            ; preds = %bb80
  %i103 = icmp sgt i32 %i87, 0
  br i1 %i103, label %bb107, label %bb105

bb105:                                            ; preds = %bb102
  %i106 = add nsw i32 %.1, 1
  br label %bb77

bb107:                                            ; preds = %bb102, %bb77
  br label %bb108

bb108:                                            ; preds = %bb136, %bb120, %bb107
  %.110 = phi i32 [ %.09, %bb107 ], [ %i131, %bb120 ], [ %.110, %bb136 ]
  %.16 = phi i32 [ %.05, %bb107 ], [ %i132, %bb120 ], [ %i137, %bb136 ]
  %i109 = icmp sgt i32 %.1, %.16
  br i1 %i109, label %bb138, label %bb111

bb111:                                            ; preds = %bb108
  %i112 = sext i32 %.16 to i64
  %i113 = getelementptr inbounds i32, ptr %arg, i64 %i112
  %i114 = load i32, ptr %i113, align 4
  %i115 = zext i32 %i114 to i64
  %i116 = getelementptr inbounds i32, ptr %arg18, i64 %i115
  %i117 = load i32, ptr %i116, align 4
  %i118 = sub nsw i32 %i117, %.116
  %i119 = icmp eq i32 %i118, 0
  br i1 %i119, label %bb120, label %bb133

bb120:                                            ; preds = %bb111
  %i121 = sext i32 %.16 to i64
  %i122 = getelementptr inbounds i32, ptr %arg, i64 %i121
  %i123 = load i32, ptr %i122, align 4
  %i124 = sext i32 %.110 to i64
  %i125 = getelementptr inbounds i32, ptr %arg, i64 %i124
  %i126 = load i32, ptr %i125, align 4
  %i127 = sext i32 %.16 to i64
  %i128 = getelementptr inbounds i32, ptr %arg, i64 %i127
  store i32 %i126, ptr %i128, align 4
  %i129 = sext i32 %.110 to i64
  %i130 = getelementptr inbounds i32, ptr %arg, i64 %i129
  store i32 %i123, ptr %i130, align 4
  %i131 = add nsw i32 %.110, -1
  %i132 = add nsw i32 %.16, -1
  br label %bb108

bb133:                                            ; preds = %bb111
  %i134 = icmp slt i32 %i118, 0
  br i1 %i134, label %bb138, label %bb136

bb136:                                            ; preds = %bb133
  %i137 = add nsw i32 %.16, -1
  br label %bb108

bb138:                                            ; preds = %bb133, %bb108
  %i139 = icmp sgt i32 %.1, %.16
  br i1 %i139, label %bb154, label %bb141

bb141:                                            ; preds = %bb138
  %i142 = sext i32 %.1 to i64
  %i143 = getelementptr inbounds i32, ptr %arg, i64 %i142
  %i144 = load i32, ptr %i143, align 4
  %i145 = sext i32 %.16 to i64
  %i146 = getelementptr inbounds i32, ptr %arg, i64 %i145
  %i147 = load i32, ptr %i146, align 4
  %i148 = sext i32 %.1 to i64
  %i149 = getelementptr inbounds i32, ptr %arg, i64 %i148
  store i32 %i147, ptr %i149, align 4
  %i150 = sext i32 %.16 to i64
  %i151 = getelementptr inbounds i32, ptr %arg, i64 %i150
  store i32 %i144, ptr %i151, align 4
  %i152 = add nsw i32 %.1, 1
  %i153 = add nsw i32 %.16, -1
  br label %bb76

bb154:                                            ; preds = %bb138
  %i155 = icmp slt i32 %.110, %.18
  br i1 %i155, label %bb27, label %bb157, !llvm.loop !46

bb157:                                            ; preds = %bb154
  %i158 = sub nsw i32 %.18, %i36
  %i159 = sub nsw i32 %.1, %.18
  %i160 = icmp slt i32 %i158, %i159
  %i162 = sub nsw i32 %.18, %i36
  %i164 = sub nsw i32 %.1, %.18
  %i166 = select i1 %i160, i32 %i162, i32 %i164
  %i167 = sub nsw i32 %.1, %i166
  br label %bb168

bb168:                                            ; preds = %bb170, %bb157
  %.014 = phi i32 [ %i36, %bb157 ], [ %i181, %bb170 ]
  %.013 = phi i32 [ %i167, %bb157 ], [ %i182, %bb170 ]
  %.03 = phi i32 [ %i166, %bb157 ], [ %i183, %bb170 ]
  %i169 = icmp sgt i32 %.03, 0
  br i1 %i169, label %bb170, label %bb184

bb170:                                            ; preds = %bb168
  %i171 = sext i32 %.014 to i64
  %i172 = getelementptr inbounds i32, ptr %arg, i64 %i171
  %i173 = load i32, ptr %i172, align 4
  %i174 = sext i32 %.013 to i64
  %i175 = getelementptr inbounds i32, ptr %arg, i64 %i174
  %i176 = load i32, ptr %i175, align 4
  %i177 = sext i32 %.014 to i64
  %i178 = getelementptr inbounds i32, ptr %arg, i64 %i177
  store i32 %i176, ptr %i178, align 4
  %i179 = sext i32 %.013 to i64
  %i180 = getelementptr inbounds i32, ptr %arg, i64 %i179
  store i32 %i173, ptr %i180, align 4
  %i181 = add nsw i32 %.014, 1
  %i182 = add nsw i32 %.013, 1
  %i183 = add nsw i32 %.03, -1
  br label %bb168, !llvm.loop !47

bb184:                                            ; preds = %bb168
  %i185 = sub nsw i32 %i39, %.110
  %i186 = sub nsw i32 %.110, %.16
  %i187 = icmp slt i32 %i185, %i186
  %i189 = sub nsw i32 %i39, %.110
  %i191 = sub nsw i32 %.110, %.16
  %i193 = select i1 %i187, i32 %i189, i32 %i191
  %i194 = sub nsw i32 %i39, %i193
  %i195 = add nsw i32 %i194, 1
  br label %bb196

bb196:                                            ; preds = %bb198, %bb184
  %.02 = phi i32 [ %.1, %bb184 ], [ %i209, %bb198 ]
  %.01 = phi i32 [ %i195, %bb184 ], [ %i210, %bb198 ]
  %.0 = phi i32 [ %i193, %bb184 ], [ %i211, %bb198 ]
  %i197 = icmp sgt i32 %.0, 0
  br i1 %i197, label %bb198, label %bb212

bb198:                                            ; preds = %bb196
  %i199 = sext i32 %.02 to i64
  %i200 = getelementptr inbounds i32, ptr %arg, i64 %i199
  %i201 = load i32, ptr %i200, align 4
  %i202 = sext i32 %.01 to i64
  %i203 = getelementptr inbounds i32, ptr %arg, i64 %i202
  %i204 = load i32, ptr %i203, align 4
  %i205 = sext i32 %.02 to i64
  %i206 = getelementptr inbounds i32, ptr %arg, i64 %i205
  store i32 %i204, ptr %i206, align 4
  %i207 = sext i32 %.01 to i64
  %i208 = getelementptr inbounds i32, ptr %arg, i64 %i207
  store i32 %i201, ptr %i208, align 4
  %i209 = add nsw i32 %.02, 1
  %i210 = add nsw i32 %.01, 1
  %i211 = add nsw i32 %.0, -1
  br label %bb196, !llvm.loop !48

bb212:                                            ; preds = %bb196
  %i213 = add nsw i32 %i36, %.1
  %i214 = sub nsw i32 %i213, %.18
  %i215 = sub nsw i32 %i214, 1
  %i216 = sub nsw i32 %.110, %.16
  %i217 = sub nsw i32 %i39, %i216
  %i218 = add nsw i32 %i217, 1
  %i219 = sub nsw i32 %i215, %i36
  %i220 = sub nsw i32 %i39, %i218
  %i221 = icmp sgt i32 %i219, %i220
  br i1 %i221, label %bb222, label %bb233

bb222:                                            ; preds = %bb212
  %i223 = sext i32 %i33 to i64
  %i224 = getelementptr inbounds [100 x i32], ptr %i, i64 0, i64 %i223
  store i32 %i36, ptr %i224, align 4
  %i225 = sext i32 %i33 to i64
  %i226 = getelementptr inbounds [100 x i32], ptr %i21, i64 0, i64 %i225
  store i32 %i215, ptr %i226, align 4
  %i227 = add nsw i32 %i33, 1
  %i228 = sext i32 %i227 to i64
  %i229 = getelementptr inbounds [100 x i32], ptr %i, i64 0, i64 %i228
  store i32 %i218, ptr %i229, align 4
  %i230 = sext i32 %i227 to i64
  %i231 = getelementptr inbounds [100 x i32], ptr %i21, i64 0, i64 %i230
  store i32 %i39, ptr %i231, align 4
  %i232 = add nsw i32 %i227, 1
  br label %bb244

bb233:                                            ; preds = %bb212
  %i234 = sext i32 %i33 to i64
  %i235 = getelementptr inbounds [100 x i32], ptr %i, i64 0, i64 %i234
  store i32 %i218, ptr %i235, align 4
  %i236 = sext i32 %i33 to i64
  %i237 = getelementptr inbounds [100 x i32], ptr %i21, i64 0, i64 %i236
  store i32 %i39, ptr %i237, align 4
  %i238 = add nsw i32 %i33, 1
  %i239 = sext i32 %i238 to i64
  %i240 = getelementptr inbounds [100 x i32], ptr %i, i64 0, i64 %i239
  store i32 %i36, ptr %i240, align 4
  %i241 = sext i32 %i238 to i64
  %i242 = getelementptr inbounds [100 x i32], ptr %i21, i64 0, i64 %i241
  store i32 %i215, ptr %i242, align 4
  %i243 = add nsw i32 %i238, 1
  br label %bb244

bb244:                                            ; preds = %bb233, %bb222
  %.112 = phi i32 [ %i232, %bb222 ], [ %i243, %bb233 ]
  br label %bb27, !llvm.loop !46

bb245:                                            ; preds = %bb27
  ret void
}

; generateMTFValues (compress.c:119-231), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }


define internal void @generateMTFValues(ptr noundef %arg) #0 {
bb:
  %i = alloca [256 x i8], align 16
  %i12 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 8
  %i13 = load ptr, ptr %i12, align 8
  %i14 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 9
  %i15 = load ptr, ptr %i14, align 8
  %i16 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 10
  %i17 = load ptr, ptr %i16, align 8
  call void @makeMaps_e(ptr noundef %arg)
  %i18 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 21
  %i19 = load i32, ptr %i18, align 4
  %i20 = add nsw i32 %i19, 1
  br label %bb21

bb21:                                             ; preds = %bb23, %bb
  %.01 = phi i32 [ 0, %bb ], [ %i28, %bb23 ]
  %i22 = icmp sle i32 %.01, %i20
  br i1 %i22, label %bb23, label %bb30

bb23:                                             ; preds = %bb21
  %i24 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 32
  %i25 = sext i32 %.01 to i64
  %i26 = getelementptr inbounds [258 x i32], ptr %i24, i64 0, i64 %i25
  store i32 0, ptr %i26, align 4
  %i28 = add nsw i32 %.01, 1
  br label %bb21, !llvm.loop !8

bb30:                                             ; preds = %bb21, %bb34
  %.1 = phi i32 [ %i39, %bb34 ], [ 0, %bb21 ]
  %i31 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 21
  %i32 = load i32, ptr %i31, align 4
  %i33 = icmp slt i32 %.1, %i32
  br i1 %i33, label %bb34, label %bb41

bb34:                                             ; preds = %bb30
  %i35 = trunc i32 %.1 to i8
  %i36 = sext i32 %.1 to i64
  %i37 = getelementptr inbounds [256 x i8], ptr %i, i64 0, i64 %i36
  store i8 %i35, ptr %i37, align 1
  %i39 = add nsw i32 %.1, 1
  br label %bb30, !llvm.loop !9

bb41:                                             ; preds = %bb30, %bb133
  %.06 = phi i32 [ %.410, %bb133 ], [ 0, %bb30 ]
  %.03 = phi i32 [ %.3, %bb133 ], [ 0, %bb30 ]
  %.2 = phi i32 [ %i134, %bb133 ], [ 0, %bb30 ]
  %i42 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i43 = load i32, ptr %i42, align 4
  %i44 = icmp slt i32 %.2, %i43
  br i1 %i44, label %bb45, label %bb135

bb45:                                             ; preds = %bb41
  %i46 = sext i32 %.2 to i64
  %i47 = getelementptr inbounds i32, ptr %i13, i64 %i46
  %i48 = load i32, ptr %i47, align 4
  %i49 = sub i32 %i48, 1
  %i50 = icmp slt i32 %i49, 0
  br i1 %i50, label %bb51, label %bb55

bb51:                                             ; preds = %bb45
  %i52 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i53 = load i32, ptr %i52, align 4
  %i54 = add nsw i32 %i49, %i53
  br label %bb55

bb55:                                             ; preds = %bb51, %bb45
  %.02 = phi i32 [ %i54, %bb51 ], [ %i49, %bb45 ]
  %i56 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 23
  %i57 = sext i32 %.02 to i64
  %i58 = getelementptr inbounds i8, ptr %i15, i64 %i57
  %i59 = load i8, ptr %i58, align 1
  %i60 = zext i8 %i59 to i64
  %i61 = getelementptr inbounds [256 x i8], ptr %i56, i64 0, i64 %i60
  %i62 = load i8, ptr %i61, align 1
  %i63 = getelementptr inbounds [256 x i8], ptr %i, i64 0, i64 0
  %i64 = load i8, ptr %i63, align 16
  %i65 = zext i8 %i64 to i32
  %i66 = zext i8 %i62 to i32
  %i67 = icmp eq i32 %i65, %i66
  br i1 %i67, label %bb68, label %bb70

bb68:                                             ; preds = %bb55
  %i69 = add nsw i32 %.03, 1
  br label %bb133

bb70:                                             ; preds = %bb55
  %i71 = icmp sgt i32 %.03, 0
  br i1 %i71, label %bb72, label %bb100

bb72:                                             ; preds = %bb70
  %i73 = add nsw i32 %.03, -1
  br label %bb74

bb74:                                             ; preds = %bb96, %bb72
  %.17 = phi i32 [ %.06, %bb72 ], [ %.28, %bb96 ]
  %.14 = phi i32 [ %i73, %bb72 ], [ %i98, %bb96 ]
  %i75 = and i32 %.14, 1
  %i76 = icmp ne i32 %i75, 0
  br i1 %i76, label %bb77, label %bb85

bb77:                                             ; preds = %bb74
  %i78 = sext i32 %.17 to i64
  %i79 = getelementptr inbounds i16, ptr %i17, i64 %i78
  store i16 1, ptr %i79, align 2
  %i80 = add nsw i32 %.17, 1
  %i81 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 32
  %i82 = getelementptr inbounds [258 x i32], ptr %i81, i64 0, i64 1
  %i83 = load i32, ptr %i82, align 4
  %i84 = add nsw i32 %i83, 1
  store i32 %i84, ptr %i82, align 4
  br label %bb93

bb85:                                             ; preds = %bb74
  %i86 = sext i32 %.17 to i64
  %i87 = getelementptr inbounds i16, ptr %i17, i64 %i86
  store i16 0, ptr %i87, align 2
  %i88 = add nsw i32 %.17, 1
  %i89 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 32
  %i90 = getelementptr inbounds [258 x i32], ptr %i89, i64 0, i64 0
  %i91 = load i32, ptr %i90, align 8
  %i92 = add nsw i32 %i91, 1
  store i32 %i92, ptr %i90, align 8
  br label %bb93

bb93:                                             ; preds = %bb85, %bb77
  %.28 = phi i32 [ %i80, %bb77 ], [ %i88, %bb85 ]
  %i94 = icmp slt i32 %.14, 2
  br i1 %i94, label %bb100, label %bb96

bb96:                                             ; preds = %bb93
  %i97 = sub nsw i32 %.14, 2
  %i98 = sdiv i32 %i97, 2
  br label %bb74

bb100:                                            ; preds = %bb93, %bb70
  %.39 = phi i32 [ %.06, %bb70 ], [ %.28, %bb93 ]
  %.25 = phi i32 [ %.03, %bb70 ], [ 0, %bb93 ]
  %i101 = getelementptr inbounds [256 x i8], ptr %i, i64 0, i64 1
  %i102 = load i8, ptr %i101, align 1
  %i103 = getelementptr inbounds [256 x i8], ptr %i, i64 0, i64 0
  %i104 = load i8, ptr %i103, align 16
  %i105 = getelementptr inbounds [256 x i8], ptr %i, i64 0, i64 1
  store i8 %i104, ptr %i105, align 1
  %i106 = getelementptr inbounds [256 x i8], ptr %i, i64 0, i64 1
  br label %bb107

bb107:                                            ; preds = %bb111, %bb100
  %.011 = phi i8 [ %i102, %bb100 ], [ %i113, %bb111 ]
  %.0 = phi ptr [ %i106, %bb100 ], [ %i112, %bb111 ]
  %i108 = zext i8 %i62 to i32
  %i109 = zext i8 %.011 to i32
  %i110 = icmp ne i32 %i108, %i109
  br i1 %i110, label %bb111, label %bb114

bb111:                                            ; preds = %bb107
  %i112 = getelementptr inbounds i8, ptr %.0, i32 1
  %i113 = load i8, ptr %i112, align 1
  store i8 %.011, ptr %i112, align 1
  br label %bb107, !llvm.loop !10

bb114:                                            ; preds = %bb107
  %i115 = getelementptr inbounds [256 x i8], ptr %i, i64 0, i64 0
  store i8 %.011, ptr %i115, align 16
  %i116 = getelementptr inbounds [256 x i8], ptr %i, i64 0, i64 0
  %i117 = ptrtoint ptr %.0 to i64
  %i118 = ptrtoint ptr %i116 to i64
  %i119 = sub i64 %i117, %i118
  %i120 = trunc i64 %i119 to i32
  %i121 = add nsw i32 %i120, 1
  %i122 = trunc i32 %i121 to i16
  %i123 = sext i32 %.39 to i64
  %i124 = getelementptr inbounds i16, ptr %i17, i64 %i123
  store i16 %i122, ptr %i124, align 2
  %i125 = add nsw i32 %.39, 1
  %i126 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 32
  %i127 = add nsw i32 %i120, 1
  %i128 = sext i32 %i127 to i64
  %i129 = getelementptr inbounds [258 x i32], ptr %i126, i64 0, i64 %i128
  %i130 = load i32, ptr %i129, align 4
  %i131 = add nsw i32 %i130, 1
  store i32 %i131, ptr %i129, align 4
  br label %bb133

bb133:                                            ; preds = %bb68, %bb114
  %.410 = phi i32 [ %.06, %bb68 ], [ %i125, %bb114 ]
  %.3 = phi i32 [ %i69, %bb68 ], [ %.25, %bb114 ]
  %i134 = add nsw i32 %.2, 1
  br label %bb41, !llvm.loop !11

bb135:                                            ; preds = %bb41
  %i136 = icmp sgt i32 %.03, 0
  br i1 %i136, label %bb137, label %bb165

bb137:                                            ; preds = %bb135
  %i138 = add nsw i32 %.03, -1
  br label %bb139

bb139:                                            ; preds = %bb161, %bb137
  %.5 = phi i32 [ %.06, %bb137 ], [ %.6, %bb161 ]
  %.4 = phi i32 [ %i138, %bb137 ], [ %i163, %bb161 ]
  %i140 = and i32 %.4, 1
  %i141 = icmp ne i32 %i140, 0
  br i1 %i141, label %bb142, label %bb150

bb142:                                            ; preds = %bb139
  %i143 = sext i32 %.5 to i64
  %i144 = getelementptr inbounds i16, ptr %i17, i64 %i143
  store i16 1, ptr %i144, align 2
  %i145 = add nsw i32 %.5, 1
  %i146 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 32
  %i147 = getelementptr inbounds [258 x i32], ptr %i146, i64 0, i64 1
  %i148 = load i32, ptr %i147, align 4
  %i149 = add nsw i32 %i148, 1
  store i32 %i149, ptr %i147, align 4
  br label %bb158

bb150:                                            ; preds = %bb139
  %i151 = sext i32 %.5 to i64
  %i152 = getelementptr inbounds i16, ptr %i17, i64 %i151
  store i16 0, ptr %i152, align 2
  %i153 = add nsw i32 %.5, 1
  %i154 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 32
  %i155 = getelementptr inbounds [258 x i32], ptr %i154, i64 0, i64 0
  %i156 = load i32, ptr %i155, align 8
  %i157 = add nsw i32 %i156, 1
  store i32 %i157, ptr %i155, align 8
  br label %bb158

bb158:                                            ; preds = %bb150, %bb142
  %.6 = phi i32 [ %i145, %bb142 ], [ %i153, %bb150 ]
  %i159 = icmp slt i32 %.4, 2
  br i1 %i159, label %bb165, label %bb161

bb161:                                            ; preds = %bb158
  %i162 = sub nsw i32 %.4, 2
  %i163 = sdiv i32 %i162, 2
  br label %bb139

bb165:                                            ; preds = %bb158, %bb135
  %.7 = phi i32 [ %.06, %bb135 ], [ %.6, %bb158 ]
  %i166 = trunc i32 %i20 to i16
  %i167 = sext i32 %.7 to i64
  %i168 = getelementptr inbounds i16, ptr %i17, i64 %i167
  store i16 %i166, ptr %i168, align 2
  %i169 = add nsw i32 %.7, 1
  %i170 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 32
  %i171 = sext i32 %i20 to i64
  %i172 = getelementptr inbounds [258 x i32], ptr %i170, i64 0, i64 %i171
  %i173 = load i32, ptr %i172, align 4
  %i174 = add nsw i32 %i173, 1
  store i32 %i174, ptr %i172, align 4
  %i175 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 31
  store i32 %i169, ptr %i175, align 4
  ret void
}

; mainSimpleSort (blocksort.c:484-555), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg


@incs = internal global [14 x i32] [i32 1, i32 4, i32 13, i32 40, i32 121, i32 364, i32 1093, i32 3280, i32 9841, i32 29524, i32 88573, i32 265720, i32 797161, i32 2391484], align 16

define internal void @mainSimpleSort(ptr noundef %arg, ptr noundef %arg4, ptr noundef %arg5, i32 noundef %arg6, i32 noundef %arg7, i32 noundef %arg8, i32 noundef %arg9, ptr noundef %arg10) #0 {
bb:
  %i = sub nsw i32 %arg8, %arg7
  %i11 = add nsw i32 %i, 1
  %i12 = icmp slt i32 %i11, 2
  br i1 %i12, label %bb135, label %bb15

bb15:                                             ; preds = %bb, %bb20
  %.0 = phi i32 [ %i21, %bb20 ], [ 0, %bb ]
  %i16 = sext i32 %.0 to i64
  %i17 = getelementptr inbounds [14 x i32], ptr @incs, i64 0, i64 %i16
  %i18 = load i32, ptr %i17, align 4
  %i19 = icmp slt i32 %i18, %i11
  br i1 %i19, label %bb20, label %bb22

bb20:                                             ; preds = %bb15
  %i21 = add nsw i32 %.0, 1
  br label %bb15, !llvm.loop !56

bb22:                                             ; preds = %bb15
  %i23 = add nsw i32 %.0, -1
  br label %bb24

bb24:                                             ; preds = %bb133, %bb22
  %.1 = phi i32 [ %i23, %bb22 ], [ %i134, %bb133 ]
  %i25 = icmp sge i32 %.1, 0
  br i1 %i25, label %bb26, label %bb135

bb26:                                             ; preds = %bb24
  %i27 = sext i32 %.1 to i64
  %i28 = getelementptr inbounds [14 x i32], ptr @incs, i64 0, i64 %i27
  %i29 = load i32, ptr %i28, align 4
  %i30 = add nsw i32 %arg7, %i29
  br label %bb31

bb31:                                             ; preds = %bb124, %bb26
  %.03 = phi i32 [ %i30, %bb26 ], [ %i127, %bb124 ]
  %i32 = icmp sgt i32 %.03, %arg8
  br i1 %i32, label %bb133, label %bb34

bb34:                                             ; preds = %bb31
  %i35 = sext i32 %.03 to i64
  %i36 = getelementptr inbounds i32, ptr %arg, i64 %i35
  %i37 = load i32, ptr %i36, align 4
  br label %bb38

bb38:                                             ; preds = %bb47, %bb34
  %.01 = phi i32 [ %.03, %bb34 ], [ %i54, %bb47 ]
  %i39 = sub nsw i32 %.01, %i29
  %i40 = sext i32 %i39 to i64
  %i41 = getelementptr inbounds i32, ptr %arg, i64 %i40
  %i42 = load i32, ptr %i41, align 4
  %i43 = add i32 %i42, %arg9
  %i44 = add i32 %i37, %arg9
  %i45 = call zeroext i8 @mainGtU(i32 noundef %i43, i32 noundef %i44, ptr noundef %arg4, ptr noundef %arg5, i32 noundef %arg6, ptr noundef %arg10)
  %i46 = icmp ne i8 %i45, 0
  br i1 %i46, label %bb47, label %bb60

bb47:                                             ; preds = %bb38
  %i48 = sub nsw i32 %.01, %i29
  %i49 = sext i32 %i48 to i64
  %i50 = getelementptr inbounds i32, ptr %arg, i64 %i49
  %i51 = load i32, ptr %i50, align 4
  %i52 = sext i32 %.01 to i64
  %i53 = getelementptr inbounds i32, ptr %arg, i64 %i52
  store i32 %i51, ptr %i53, align 4
  %i54 = sub nsw i32 %.01, %i29
  %i55 = add nsw i32 %arg7, %i29
  %i56 = sub nsw i32 %i55, 1
  %i57 = icmp sle i32 %i54, %i56
  br i1 %i57, label %bb60, label %bb38, !llvm.loop !57

bb60:                                             ; preds = %bb47, %bb38
  %.12 = phi i32 [ %.01, %bb38 ], [ %i54, %bb47 ]
  %i61 = sext i32 %.12 to i64
  %i62 = getelementptr inbounds i32, ptr %arg, i64 %i61
  store i32 %i37, ptr %i62, align 4
  %i63 = add nsw i32 %.03, 1
  %i64 = icmp sgt i32 %i63, %arg8
  br i1 %i64, label %bb133, label %bb66

bb66:                                             ; preds = %bb60
  %i67 = sext i32 %i63 to i64
  %i68 = getelementptr inbounds i32, ptr %arg, i64 %i67
  %i69 = load i32, ptr %i68, align 4
  br label %bb70

bb70:                                             ; preds = %bb79, %bb66
  %.2 = phi i32 [ %i63, %bb66 ], [ %i86, %bb79 ]
  %i71 = sub nsw i32 %.2, %i29
  %i72 = sext i32 %i71 to i64
  %i73 = getelementptr inbounds i32, ptr %arg, i64 %i72
  %i74 = load i32, ptr %i73, align 4
  %i75 = add i32 %i74, %arg9
  %i76 = add i32 %i69, %arg9
  %i77 = call zeroext i8 @mainGtU(i32 noundef %i75, i32 noundef %i76, ptr noundef %arg4, ptr noundef %arg5, i32 noundef %arg6, ptr noundef %arg10)
  %i78 = icmp ne i8 %i77, 0
  br i1 %i78, label %bb79, label %bb92

bb79:                                             ; preds = %bb70
  %i80 = sub nsw i32 %.2, %i29
  %i81 = sext i32 %i80 to i64
  %i82 = getelementptr inbounds i32, ptr %arg, i64 %i81
  %i83 = load i32, ptr %i82, align 4
  %i84 = sext i32 %.2 to i64
  %i85 = getelementptr inbounds i32, ptr %arg, i64 %i84
  store i32 %i83, ptr %i85, align 4
  %i86 = sub nsw i32 %.2, %i29
  %i87 = add nsw i32 %arg7, %i29
  %i88 = sub nsw i32 %i87, 1
  %i89 = icmp sle i32 %i86, %i88
  br i1 %i89, label %bb92, label %bb70, !llvm.loop !58

bb92:                                             ; preds = %bb79, %bb70
  %.3 = phi i32 [ %.2, %bb70 ], [ %i86, %bb79 ]
  %i93 = sext i32 %.3 to i64
  %i94 = getelementptr inbounds i32, ptr %arg, i64 %i93
  store i32 %i69, ptr %i94, align 4
  %i95 = add nsw i32 %i63, 1
  %i96 = icmp sgt i32 %i95, %arg8
  br i1 %i96, label %bb133, label %bb98

bb98:                                             ; preds = %bb92
  %i99 = sext i32 %i95 to i64
  %i100 = getelementptr inbounds i32, ptr %arg, i64 %i99
  %i101 = load i32, ptr %i100, align 4
  br label %bb102

bb102:                                            ; preds = %bb111, %bb98
  %.4 = phi i32 [ %i95, %bb98 ], [ %i118, %bb111 ]
  %i103 = sub nsw i32 %.4, %i29
  %i104 = sext i32 %i103 to i64
  %i105 = getelementptr inbounds i32, ptr %arg, i64 %i104
  %i106 = load i32, ptr %i105, align 4
  %i107 = add i32 %i106, %arg9
  %i108 = add i32 %i101, %arg9
  %i109 = call zeroext i8 @mainGtU(i32 noundef %i107, i32 noundef %i108, ptr noundef %arg4, ptr noundef %arg5, i32 noundef %arg6, ptr noundef %arg10)
  %i110 = icmp ne i8 %i109, 0
  br i1 %i110, label %bb111, label %bb124

bb111:                                            ; preds = %bb102
  %i112 = sub nsw i32 %.4, %i29
  %i113 = sext i32 %i112 to i64
  %i114 = getelementptr inbounds i32, ptr %arg, i64 %i113
  %i115 = load i32, ptr %i114, align 4
  %i116 = sext i32 %.4 to i64
  %i117 = getelementptr inbounds i32, ptr %arg, i64 %i116
  store i32 %i115, ptr %i117, align 4
  %i118 = sub nsw i32 %.4, %i29
  %i119 = add nsw i32 %arg7, %i29
  %i120 = sub nsw i32 %i119, 1
  %i121 = icmp sle i32 %i118, %i120
  br i1 %i121, label %bb124, label %bb102, !llvm.loop !59

bb124:                                            ; preds = %bb111, %bb102
  %.5 = phi i32 [ %.4, %bb102 ], [ %i118, %bb111 ]
  %i125 = sext i32 %.5 to i64
  %i126 = getelementptr inbounds i32, ptr %arg, i64 %i125
  store i32 %i101, ptr %i126, align 4
  %i127 = add nsw i32 %i95, 1
  %i128 = load i32, ptr %arg10, align 4
  %i129 = icmp slt i32 %i128, 0
  br i1 %i129, label %bb135, label %bb31

bb133:                                            ; preds = %bb31, %bb60, %bb92
  %i134 = add nsw i32 %.1, -1
  br label %bb24, !llvm.loop !60

bb135:                                            ; preds = %bb124, %bb, %bb24
  ret void
}

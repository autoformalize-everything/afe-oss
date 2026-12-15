; BZ2_hbCreateDecodeTables (huffman.c:170-200), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define dso_local void @BZ2_hbCreateDecodeTables(ptr noundef %arg, ptr noundef %arg6, ptr noundef %arg7, ptr noundef %arg8, i32 noundef %arg9, i32 noundef %arg10, i32 noundef %arg11) #0 {
bb:
  br label %bb12

bb12:                                             ; preds = %bb30, %bb
  %.03 = phi i32 [ 0, %bb ], [ %.14, %bb30 ]
  %.02 = phi i32 [ %arg9, %bb ], [ %i31, %bb30 ]
  %i = icmp sle i32 %.02, %arg10
  br i1 %i, label %bb14, label %bb33

bb14:                                             ; preds = %bb12, %bb27
  %.14 = phi i32 [ %.25, %bb27 ], [ %.03, %bb12 ]
  %.01 = phi i32 [ %i28, %bb27 ], [ 0, %bb12 ]
  %i15 = icmp slt i32 %.01, %arg11
  br i1 %i15, label %bb16, label %bb30

bb16:                                             ; preds = %bb14
  %i17 = sext i32 %.01 to i64
  %i18 = getelementptr inbounds i8, ptr %arg8, i64 %i17
  %i19 = load i8, ptr %i18, align 1
  %i20 = zext i8 %i19 to i32
  %i21 = icmp eq i32 %i20, %.02
  br i1 %i21, label %bb22, label %bb27

bb22:                                             ; preds = %bb16
  %i23 = sext i32 %.14 to i64
  %i24 = getelementptr inbounds i32, ptr %arg7, i64 %i23
  store i32 %.01, ptr %i24, align 4
  %i25 = add nsw i32 %.14, 1
  br label %bb27

bb27:                                             ; preds = %bb16, %bb22
  %.25 = phi i32 [ %i25, %bb22 ], [ %.14, %bb16 ]
  %i28 = add nsw i32 %.01, 1
  br label %bb14, !llvm.loop !17

bb30:                                             ; preds = %bb14
  %i31 = add nsw i32 %.02, 1
  br label %bb12, !llvm.loop !18

bb33:                                             ; preds = %bb12, %bb35
  %.1 = phi i32 [ %i39, %bb35 ], [ 0, %bb12 ]
  %i34 = icmp slt i32 %.1, 23
  br i1 %i34, label %bb35, label %bb41

bb35:                                             ; preds = %bb33
  %i36 = sext i32 %.1 to i64
  %i37 = getelementptr inbounds i32, ptr %arg6, i64 %i36
  store i32 0, ptr %i37, align 4
  %i39 = add nsw i32 %.1, 1
  br label %bb33, !llvm.loop !19

bb41:                                             ; preds = %bb33, %bb43
  %.2 = phi i32 [ %i54, %bb43 ], [ 0, %bb33 ]
  %i42 = icmp slt i32 %.2, %arg11
  br i1 %i42, label %bb43, label %bb56

bb43:                                             ; preds = %bb41
  %i44 = sext i32 %.2 to i64
  %i45 = getelementptr inbounds i8, ptr %arg8, i64 %i44
  %i46 = load i8, ptr %i45, align 1
  %i47 = zext i8 %i46 to i32
  %i48 = add nsw i32 %i47, 1
  %i49 = sext i32 %i48 to i64
  %i50 = getelementptr inbounds i32, ptr %arg6, i64 %i49
  %i51 = load i32, ptr %i50, align 4
  %i52 = add nsw i32 %i51, 1
  store i32 %i52, ptr %i50, align 4
  %i54 = add nsw i32 %.2, 1
  br label %bb41, !llvm.loop !20

bb56:                                             ; preds = %bb41, %bb58
  %.3 = phi i32 [ %i68, %bb58 ], [ 1, %bb41 ]
  %i57 = icmp slt i32 %.3, 23
  br i1 %i57, label %bb58, label %bb70

bb58:                                             ; preds = %bb56
  %i59 = sub nsw i32 %.3, 1
  %i60 = sext i32 %i59 to i64
  %i61 = getelementptr inbounds i32, ptr %arg6, i64 %i60
  %i62 = load i32, ptr %i61, align 4
  %i63 = sext i32 %.3 to i64
  %i64 = getelementptr inbounds i32, ptr %arg6, i64 %i63
  %i65 = load i32, ptr %i64, align 4
  %i66 = add nsw i32 %i65, %i62
  store i32 %i66, ptr %i64, align 4
  %i68 = add nsw i32 %.3, 1
  br label %bb56, !llvm.loop !21

bb70:                                             ; preds = %bb56, %bb72
  %.4 = phi i32 [ %i76, %bb72 ], [ 0, %bb56 ]
  %i71 = icmp slt i32 %.4, 23
  br i1 %i71, label %bb72, label %bb78

bb72:                                             ; preds = %bb70
  %i73 = sext i32 %.4 to i64
  %i74 = getelementptr inbounds i32, ptr %arg, i64 %i73
  store i32 0, ptr %i74, align 4
  %i76 = add nsw i32 %.4, 1
  br label %bb70, !llvm.loop !22

bb78:                                             ; preds = %bb70, %bb80
  %.5 = phi i32 [ %i95, %bb80 ], [ %arg9, %bb70 ]
  %.0 = phi i32 [ %i93, %bb80 ], [ 0, %bb70 ]
  %i79 = icmp sle i32 %.5, %arg10
  br i1 %i79, label %bb80, label %bb96

bb80:                                             ; preds = %bb78
  %i81 = add nsw i32 %.5, 1
  %i82 = sext i32 %i81 to i64
  %i83 = getelementptr inbounds i32, ptr %arg6, i64 %i82
  %i84 = load i32, ptr %i83, align 4
  %i85 = sext i32 %.5 to i64
  %i86 = getelementptr inbounds i32, ptr %arg6, i64 %i85
  %i87 = load i32, ptr %i86, align 4
  %i88 = sub nsw i32 %i84, %i87
  %i89 = add nsw i32 %.0, %i88
  %i90 = sub nsw i32 %i89, 1
  %i91 = sext i32 %.5 to i64
  %i92 = getelementptr inbounds i32, ptr %arg, i64 %i91
  store i32 %i90, ptr %i92, align 4
  %i93 = shl i32 %i89, 1
  %i95 = add nsw i32 %.5, 1
  br label %bb78, !llvm.loop !23

bb96:                                             ; preds = %bb78
  %i97 = add nsw i32 %arg9, 1
  br label %bb98

bb98:                                             ; preds = %bb100, %bb96
  %.6 = phi i32 [ %i97, %bb96 ], [ %i114, %bb100 ]
  %i99 = icmp sle i32 %.6, %arg10
  br i1 %i99, label %bb100, label %bb115

bb100:                                            ; preds = %bb98
  %i101 = sub nsw i32 %.6, 1
  %i102 = sext i32 %i101 to i64
  %i103 = getelementptr inbounds i32, ptr %arg, i64 %i102
  %i104 = load i32, ptr %i103, align 4
  %i105 = add nsw i32 %i104, 1
  %i106 = shl i32 %i105, 1
  %i107 = sext i32 %.6 to i64
  %i108 = getelementptr inbounds i32, ptr %arg6, i64 %i107
  %i109 = load i32, ptr %i108, align 4
  %i110 = sub nsw i32 %i106, %i109
  %i111 = sext i32 %.6 to i64
  %i112 = getelementptr inbounds i32, ptr %arg6, i64 %i111
  store i32 %i110, ptr %i112, align 4
  %i114 = add nsw i32 %.6, 1
  br label %bb98, !llvm.loop !24

bb115:                                            ; preds = %bb98
  ret void
}

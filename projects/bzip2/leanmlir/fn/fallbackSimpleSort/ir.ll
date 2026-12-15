; fallbackSimpleSort (blocksort.c:30-59), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define internal void @fallbackSimpleSort(ptr noundef %arg, ptr noundef %arg3, i32 noundef %arg4, i32 noundef %arg5) #0 {
bb:
  %i = icmp eq i32 %arg4, %arg5
  br i1 %i, label %bb89, label %bb7

bb7:                                              ; preds = %bb
  %i8 = sub nsw i32 %arg5, %arg4
  %i9 = icmp sgt i32 %i8, 3
  br i1 %i9, label %bb10, label %bb50

bb10:                                             ; preds = %bb7
  %i11 = sub nsw i32 %arg5, 4
  br label %bb12

bb12:                                             ; preds = %bb43, %bb10
  %.01 = phi i32 [ %i11, %bb10 ], [ %i48, %bb43 ]
  %i13 = icmp sge i32 %.01, %arg4
  br i1 %i13, label %bb14, label %bb50

bb14:                                             ; preds = %bb12
  %i15 = sext i32 %.01 to i64
  %i16 = getelementptr inbounds i32, ptr %arg, i64 %i15
  %i17 = load i32, ptr %i16, align 4
  %i18 = sext i32 %i17 to i64
  %i19 = getelementptr inbounds i32, ptr %arg3, i64 %i18
  %i20 = load i32, ptr %i19, align 4
  %i21 = add nsw i32 %.01, 4
  br label %bb22

bb22:                                             ; preds = %bb34, %bb14
  %.0 = phi i32 [ %i21, %bb14 ], [ %i42, %bb34 ]
  %i23 = icmp sle i32 %.0, %arg5
  br i1 %i23, label %bb24, label %bb43

bb24:                                             ; preds = %bb22
  %i25 = sext i32 %.0 to i64
  %i26 = getelementptr inbounds i32, ptr %arg, i64 %i25
  %i27 = load i32, ptr %i26, align 4
  %i28 = zext i32 %i27 to i64
  %i29 = getelementptr inbounds i32, ptr %arg3, i64 %i28
  %i30 = load i32, ptr %i29, align 4
  %i31 = icmp ugt i32 %i20, %i30
  br i1 %i31, label %bb34, label %bb43

bb34:                                             ; preds = %bb24
  %i35 = sext i32 %.0 to i64
  %i36 = getelementptr inbounds i32, ptr %arg, i64 %i35
  %i37 = load i32, ptr %i36, align 4
  %i38 = sub nsw i32 %.0, 4
  %i39 = sext i32 %i38 to i64
  %i40 = getelementptr inbounds i32, ptr %arg, i64 %i39
  store i32 %i37, ptr %i40, align 4
  %i42 = add nsw i32 %.0, 4
  br label %bb22, !llvm.loop !49

bb43:                                             ; preds = %bb22, %bb24
  %i44 = sub nsw i32 %.0, 4
  %i45 = sext i32 %i44 to i64
  %i46 = getelementptr inbounds i32, ptr %arg, i64 %i45
  store i32 %i17, ptr %i46, align 4
  %i48 = add nsw i32 %.01, -1
  br label %bb12, !llvm.loop !50

bb50:                                             ; preds = %bb12, %bb7
  %i51 = sub nsw i32 %arg5, 1
  br label %bb52

bb52:                                             ; preds = %bb83, %bb50
  %.12 = phi i32 [ %i51, %bb50 ], [ %i88, %bb83 ]
  %i53 = icmp sge i32 %.12, %arg4
  br i1 %i53, label %bb54, label %bb89

bb54:                                             ; preds = %bb52
  %i55 = sext i32 %.12 to i64
  %i56 = getelementptr inbounds i32, ptr %arg, i64 %i55
  %i57 = load i32, ptr %i56, align 4
  %i58 = sext i32 %i57 to i64
  %i59 = getelementptr inbounds i32, ptr %arg3, i64 %i58
  %i60 = load i32, ptr %i59, align 4
  %i61 = add nsw i32 %.12, 1
  br label %bb62

bb62:                                             ; preds = %bb74, %bb54
  %.1 = phi i32 [ %i61, %bb54 ], [ %i82, %bb74 ]
  %i63 = icmp sle i32 %.1, %arg5
  br i1 %i63, label %bb64, label %bb83

bb64:                                             ; preds = %bb62
  %i65 = sext i32 %.1 to i64
  %i66 = getelementptr inbounds i32, ptr %arg, i64 %i65
  %i67 = load i32, ptr %i66, align 4
  %i68 = zext i32 %i67 to i64
  %i69 = getelementptr inbounds i32, ptr %arg3, i64 %i68
  %i70 = load i32, ptr %i69, align 4
  %i71 = icmp ugt i32 %i60, %i70
  br i1 %i71, label %bb74, label %bb83

bb74:                                             ; preds = %bb64
  %i75 = sext i32 %.1 to i64
  %i76 = getelementptr inbounds i32, ptr %arg, i64 %i75
  %i77 = load i32, ptr %i76, align 4
  %i78 = sub nsw i32 %.1, 1
  %i79 = sext i32 %i78 to i64
  %i80 = getelementptr inbounds i32, ptr %arg, i64 %i79
  store i32 %i77, ptr %i80, align 4
  %i82 = add nsw i32 %.1, 1
  br label %bb62, !llvm.loop !51

bb83:                                             ; preds = %bb62, %bb64
  %i84 = sub nsw i32 %.1, 1
  %i85 = sext i32 %i84 to i64
  %i86 = getelementptr inbounds i32, ptr %arg, i64 %i85
  store i32 %i57, ptr %i86, align 4
  %i88 = add nsw i32 %.12, -1
  br label %bb52, !llvm.loop !52

bb89:                                             ; preds = %bb, %bb52
  ret void
}

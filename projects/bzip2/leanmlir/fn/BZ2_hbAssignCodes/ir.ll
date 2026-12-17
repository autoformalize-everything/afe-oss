; BZ2_hbAssignCodes (huffman.c:152-166), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define dso_local void @BZ2_hbAssignCodes(ptr noundef %arg, ptr noundef %arg3, i32 noundef %arg4, i32 noundef %arg5, i32 noundef %arg6) #0 {
bb:
  br label %bb7

bb7:                                              ; preds = %bb24, %bb
  %.02 = phi i32 [ %arg4, %bb ], [ %i27, %bb24 ]
  %.01 = phi i32 [ 0, %bb ], [ %i25, %bb24 ]
  %i = icmp sle i32 %.02, %arg5
  br i1 %i, label %bb9, label %bb28

bb9:                                              ; preds = %bb7, %bb22
  %.1 = phi i32 [ %.2, %bb22 ], [ %.01, %bb7 ]
  %.0 = phi i32 [ %i23, %bb22 ], [ 0, %bb7 ]
  %i10 = icmp slt i32 %.0, %arg6
  br i1 %i10, label %bb11, label %bb24

bb11:                                             ; preds = %bb9
  %i12 = sext i32 %.0 to i64
  %i13 = getelementptr inbounds i8, ptr %arg3, i64 %i12
  %i14 = load i8, ptr %i13, align 1
  %i15 = zext i8 %i14 to i32
  %i16 = icmp eq i32 %i15, %.02
  br i1 %i16, label %bb17, label %bb22

bb17:                                             ; preds = %bb11
  %i18 = sext i32 %.0 to i64
  %i19 = getelementptr inbounds i32, ptr %arg, i64 %i18
  store i32 %.1, ptr %i19, align 4
  %i20 = add nsw i32 %.1, 1
  br label %bb22

bb22:                                             ; preds = %bb11, %bb17
  %.2 = phi i32 [ %i20, %bb17 ], [ %.1, %bb11 ]
  %i23 = add nsw i32 %.0, 1
  br label %bb9, !llvm.loop !15

bb24:                                             ; preds = %bb9
  %i25 = shl i32 %.1, 1
  %i27 = add nsw i32 %.02, 1
  br label %bb7, !llvm.loop !16

bb28:                                             ; preds = %bb7
  ret void
}

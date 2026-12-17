; BZ2_indexIntoF (bzlib.c:687-698), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define dso_local i32 @BZ2_indexIntoF(i32 noundef %arg, ptr noundef %arg3) #0 {
bb:
  br label %bb4

bb4:                                              ; preds = %bb4, %bb
  %.01 = phi i32 [ 0, %bb ], [ %i5..01, %bb4 ]
  %.0 = phi i32 [ 256, %bb ], [ %.0.i5, %bb4 ]
  %i = add nsw i32 %.01, %.0
  %i5 = ashr i32 %i, 1
  %i6 = sext i32 %i5 to i64
  %i7 = getelementptr inbounds i32, ptr %arg3, i64 %i6
  %i8 = load i32, ptr %i7, align 4
  %i9 = icmp sge i32 %arg, %i8
  %i5..01 = select i1 %i9, i32 %i5, i32 %.01
  %.0.i5 = select i1 %i9, i32 %.0, i32 %i5
  %i14 = sub nsw i32 %.0.i5, %i5..01
  %i15 = icmp ne i32 %i14, 1
  br i1 %i15, label %bb4, label %bb16, !llvm.loop !8

bb16:                                             ; preds = %bb4
  ret i32 %i5..01
}

; prepare_new_block (bzlib.c:116-126), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }


define internal void @prepare_new_block(ptr noundef %arg) #0 {
bb:
  %i = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  store i32 0, ptr %i, align 4
  %i1 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 19
  store i32 0, ptr %i1, align 4
  %i2 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 20
  store i32 0, ptr %i2, align 8
  %i3 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 26
  store i32 -1, ptr %i3, align 8
  br label %bb4

bb4:                                              ; preds = %bb6, %bb
  %.0 = phi i32 [ 0, %bb ], [ %i11, %bb6 ]
  %i5 = icmp slt i32 %.0, 256
  br i1 %i5, label %bb6, label %bb12

bb6:                                              ; preds = %bb4
  %i7 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 22
  %i8 = sext i32 %.0 to i64
  %i9 = getelementptr inbounds [256 x i8], ptr %i7, i64 0, i64 %i8
  store i8 0, ptr %i9, align 1
  %i11 = add nsw i32 %.0, 1
  br label %bb4, !llvm.loop !6

bb12:                                             ; preds = %bb4
  %i13 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 29
  %i14 = load i32, ptr %i13, align 4
  %i15 = add nsw i32 %i14, 1
  store i32 %i15, ptr %i13, align 4
  ret void
}

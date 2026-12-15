; makeMaps_d (decompress.c:26-36), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.DState = type { ptr, i32, i8, i32, i8, i32, i32, i32, i32, i32, i8, i32, i32, i32, i32, i32, [256 x i32], i32, [257 x i32], [257 x i32], ptr, ptr, ptr, i32, i32, i32, i32, i32, [256 x i8], [16 x i8], [256 x i8], [4096 x i8], [16 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [6 x [258 x i32]], [6 x i32], i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, ptr, ptr, ptr }


define internal void @makeMaps_d(ptr noundef %arg) #0 {
bb:
  %i = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 27
  store i32 0, ptr %i, align 8
  br label %bb1

bb1:                                              ; preds = %bb20, %bb
  %.0 = phi i32 [ 0, %bb ], [ %i21, %bb20 ]
  %i2 = icmp slt i32 %.0, 256
  br i1 %i2, label %bb3, label %bb22

bb3:                                              ; preds = %bb1
  %i4 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 28
  %i5 = sext i32 %.0 to i64
  %i6 = getelementptr inbounds [256 x i8], ptr %i4, i64 0, i64 %i5
  %i7 = load i8, ptr %i6, align 1
  %i8 = icmp ne i8 %i7, 0
  br i1 %i8, label %bb9, label %bb20

bb9:                                              ; preds = %bb3
  %i10 = trunc i32 %.0 to i8
  %i11 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 30
  %i12 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 27
  %i13 = load i32, ptr %i12, align 8
  %i14 = sext i32 %i13 to i64
  %i15 = getelementptr inbounds [256 x i8], ptr %i11, i64 0, i64 %i14
  store i8 %i10, ptr %i15, align 1
  %i16 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 27
  %i17 = load i32, ptr %i16, align 8
  %i18 = add nsw i32 %i17, 1
  store i32 %i18, ptr %i16, align 8
  br label %bb20

bb20:                                             ; preds = %bb3, %bb9
  %i21 = add nsw i32 %.0, 1
  br label %bb1, !llvm.loop !39

bb22:                                             ; preds = %bb1
  ret void
}

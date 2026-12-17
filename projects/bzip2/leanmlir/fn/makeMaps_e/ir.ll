; makeMaps_e (compress.c:105-115), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }


define internal void @makeMaps_e(ptr noundef %arg) #0 {
bb:
  %i = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 21
  store i32 0, ptr %i, align 4
  br label %bb1

bb1:                                              ; preds = %bb20, %bb
  %.0 = phi i32 [ 0, %bb ], [ %i21, %bb20 ]
  %i2 = icmp slt i32 %.0, 256
  br i1 %i2, label %bb3, label %bb22

bb3:                                              ; preds = %bb1
  %i4 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 22
  %i5 = sext i32 %.0 to i64
  %i6 = getelementptr inbounds [256 x i8], ptr %i4, i64 0, i64 %i5
  %i7 = load i8, ptr %i6, align 1
  %i8 = icmp ne i8 %i7, 0
  br i1 %i8, label %bb9, label %bb20

bb9:                                              ; preds = %bb3
  %i10 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 21
  %i11 = load i32, ptr %i10, align 4
  %i12 = trunc i32 %i11 to i8
  %i13 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 23
  %i14 = sext i32 %.0 to i64
  %i15 = getelementptr inbounds [256 x i8], ptr %i13, i64 0, i64 %i14
  store i8 %i12, ptr %i15, align 1
  %i16 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 21
  %i17 = load i32, ptr %i16, align 4
  %i18 = add nsw i32 %i17, 1
  store i32 %i18, ptr %i16, align 4
  br label %bb20

bb20:                                             ; preds = %bb3, %bb9
  %i21 = add nsw i32 %.0, 1
  br label %bb1, !llvm.loop !47

bb22:                                             ; preds = %bb1
  ret void
}

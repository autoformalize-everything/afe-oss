; bsW (compress.c:71-78), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }


define internal void @bsW(ptr noundef %arg, i32 noundef %arg1, i32 noundef %arg2) #0 {
bb:
  br label %bb3

bb3:                                              ; preds = %bb6, %bb
  %i = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 25
  %i4 = load i32, ptr %i, align 4
  %i5 = icmp sge i32 %i4, 8
  br i1 %i5, label %bb6, label %bb26

bb6:                                              ; preds = %bb3
  %i7 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 24
  %i8 = load i32, ptr %i7, align 8
  %i9 = lshr i32 %i8, 24
  %i10 = trunc i32 %i9 to i8
  %i11 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 11
  %i12 = load ptr, ptr %i11, align 8
  %i13 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 19
  %i14 = load i32, ptr %i13, align 4
  %i15 = sext i32 %i14 to i64
  %i16 = getelementptr inbounds i8, ptr %i12, i64 %i15
  store i8 %i10, ptr %i16, align 1
  %i17 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 19
  %i18 = load i32, ptr %i17, align 4
  %i19 = add nsw i32 %i18, 1
  store i32 %i19, ptr %i17, align 4
  %i20 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 24
  %i21 = load i32, ptr %i20, align 8
  %i22 = shl i32 %i21, 8
  store i32 %i22, ptr %i20, align 8
  %i23 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 25
  %i24 = load i32, ptr %i23, align 4
  %i25 = sub nsw i32 %i24, 8
  store i32 %i25, ptr %i23, align 4
  br label %bb3, !llvm.loop !6

bb26:                                             ; preds = %bb3
  %i27 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 25
  %i28 = load i32, ptr %i27, align 4
  %i29 = sub nsw i32 32, %i28
  %i30 = sub nsw i32 %i29, %arg1
  %i31 = shl i32 %arg2, %i30
  %i32 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 24
  %i33 = load i32, ptr %i32, align 8
  %i34 = or i32 %i33, %i31
  store i32 %i34, ptr %i32, align 8
  %i35 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 25
  %i36 = load i32, ptr %i35, align 4
  %i37 = add nsw i32 %i36, %arg1
  store i32 %i37, ptr %i35, align 4
  ret void
}

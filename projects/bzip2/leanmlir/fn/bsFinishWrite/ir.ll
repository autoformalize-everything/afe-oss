; bsFinishWrite (compress.c:45-54), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }


define internal void @bsFinishWrite(ptr noundef %arg) #0 {
bb:
  br label %bb1

bb1:                                              ; preds = %bb4, %bb
  %i = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 25
  %i2 = load i32, ptr %i, align 4
  %i3 = icmp sgt i32 %i2, 0
  br i1 %i3, label %bb4, label %bb24

bb4:                                              ; preds = %bb1
  %i5 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 24
  %i6 = load i32, ptr %i5, align 8
  %i7 = lshr i32 %i6, 24
  %i8 = trunc i32 %i7 to i8
  %i9 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 11
  %i10 = load ptr, ptr %i9, align 8
  %i11 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 19
  %i12 = load i32, ptr %i11, align 4
  %i13 = sext i32 %i12 to i64
  %i14 = getelementptr inbounds i8, ptr %i10, i64 %i13
  store i8 %i8, ptr %i14, align 1
  %i15 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 19
  %i16 = load i32, ptr %i15, align 4
  %i17 = add nsw i32 %i16, 1
  store i32 %i17, ptr %i15, align 4
  %i18 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 24
  %i19 = load i32, ptr %i18, align 8
  %i20 = shl i32 %i19, 8
  store i32 %i20, ptr %i18, align 8
  %i21 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 25
  %i22 = load i32, ptr %i21, align 4
  %i23 = sub nsw i32 %i22, 8
  store i32 %i23, ptr %i21, align 4
  br label %bb1, !llvm.loop !46

bb24:                                             ; preds = %bb1
  ret void
}

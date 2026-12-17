; copy_output_until_stop (bzlib.c:333-356), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }


define internal zeroext i8 @copy_output_until_stop(ptr noundef %arg) #0 {
bb:
  br label %bb1

bb1:                                              ; preds = %bb55, %bb
  %.0 = phi i8 [ 0, %bb ], [ 1, %bb55 ]
  %i = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i2 = load ptr, ptr %i, align 8
  %i3 = getelementptr inbounds %struct.bz_stream, ptr %i2, i32 0, i32 5
  %i4 = load i32, ptr %i3, align 8
  %i5 = icmp eq i32 %i4, 0
  br i1 %i5, label %bb56, label %bb7

bb7:                                              ; preds = %bb1
  %i8 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 20
  %i9 = load i32, ptr %i8, align 8
  %i10 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 19
  %i11 = load i32, ptr %i10, align 4
  %i12 = icmp sge i32 %i9, %i11
  br i1 %i12, label %bb56, label %bb14

bb14:                                             ; preds = %bb7
  %i15 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 11
  %i16 = load ptr, ptr %i15, align 8
  %i17 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 20
  %i18 = load i32, ptr %i17, align 8
  %i19 = sext i32 %i18 to i64
  %i20 = getelementptr inbounds i8, ptr %i16, i64 %i19
  %i21 = load i8, ptr %i20, align 1
  %i22 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i23 = load ptr, ptr %i22, align 8
  %i24 = getelementptr inbounds %struct.bz_stream, ptr %i23, i32 0, i32 4
  %i25 = load ptr, ptr %i24, align 8
  store i8 %i21, ptr %i25, align 1
  %i26 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 20
  %i27 = load i32, ptr %i26, align 8
  %i28 = add nsw i32 %i27, 1
  store i32 %i28, ptr %i26, align 8
  %i29 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i30 = load ptr, ptr %i29, align 8
  %i31 = getelementptr inbounds %struct.bz_stream, ptr %i30, i32 0, i32 5
  %i32 = load i32, ptr %i31, align 8
  %i33 = add i32 %i32, -1
  store i32 %i33, ptr %i31, align 8
  %i34 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i35 = load ptr, ptr %i34, align 8
  %i36 = getelementptr inbounds %struct.bz_stream, ptr %i35, i32 0, i32 4
  %i37 = load ptr, ptr %i36, align 8
  %i38 = getelementptr inbounds i8, ptr %i37, i32 1
  store ptr %i38, ptr %i36, align 8
  %i39 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i40 = load ptr, ptr %i39, align 8
  %i41 = getelementptr inbounds %struct.bz_stream, ptr %i40, i32 0, i32 6
  %i42 = load i32, ptr %i41, align 4
  %i43 = add i32 %i42, 1
  store i32 %i43, ptr %i41, align 4
  %i44 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i45 = load ptr, ptr %i44, align 8
  %i46 = getelementptr inbounds %struct.bz_stream, ptr %i45, i32 0, i32 6
  %i47 = load i32, ptr %i46, align 4
  %i48 = icmp eq i32 %i47, 0
  br i1 %i48, label %bb49, label %bb55

bb49:                                             ; preds = %bb14
  %i50 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 0
  %i51 = load ptr, ptr %i50, align 8
  %i52 = getelementptr inbounds %struct.bz_stream, ptr %i51, i32 0, i32 7
  %i53 = load i32, ptr %i52, align 8
  %i54 = add i32 %i53, 1
  store i32 %i54, ptr %i52, align 8
  br label %bb55

bb55:                                             ; preds = %bb49, %bb14
  br label %bb1

bb56:                                             ; preds = %bb7, %bb1
  ret i8 %.0
}

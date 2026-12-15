; BZ2_bzDecompressEnd (bzlib.c:862-878), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.DState = type { ptr, i32, i8, i32, i8, i32, i32, i32, i32, i32, i8, i32, i32, i32, i32, i32, [256 x i32], i32, [257 x i32], [257 x i32], ptr, ptr, ptr, i32, i32, i32, i32, i32, [256 x i8], [16 x i8], [256 x i8], [4096 x i8], [16 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [6 x [258 x i32]], [6 x i32], i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, ptr, ptr, ptr }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }


define dso_local i32 @BZ2_bzDecompressEnd(ptr noundef %arg) #0 {
bb:
  %i = icmp eq ptr %arg, null
  br i1 %i, label %bb53, label %bb2

bb2:                                              ; preds = %bb
  %i3 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 8
  %i4 = load ptr, ptr %i3, align 8
  %i5 = icmp eq ptr %i4, null
  br i1 %i5, label %bb53, label %bb7

bb7:                                              ; preds = %bb2
  %i8 = getelementptr inbounds %struct.DState, ptr %i4, i32 0, i32 0
  %i9 = load ptr, ptr %i8, align 8
  %i10 = icmp ne ptr %i9, %arg
  br i1 %i10, label %bb53, label %bb12

bb12:                                             ; preds = %bb7
  %i13 = getelementptr inbounds %struct.DState, ptr %i4, i32 0, i32 20
  %i14 = load ptr, ptr %i13, align 8
  %i15 = icmp ne ptr %i14, null
  br i1 %i15, label %bb16, label %bb23

bb16:                                             ; preds = %bb12
  %i17 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 10
  %i18 = load ptr, ptr %i17, align 8
  %i19 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 11
  %i20 = load ptr, ptr %i19, align 8
  %i21 = getelementptr inbounds %struct.DState, ptr %i4, i32 0, i32 20
  %i22 = load ptr, ptr %i21, align 8
  call void %i18(ptr noundef %i20, ptr noundef %i22)
  br label %bb23

bb23:                                             ; preds = %bb16, %bb12
  %i24 = getelementptr inbounds %struct.DState, ptr %i4, i32 0, i32 21
  %i25 = load ptr, ptr %i24, align 8
  %i26 = icmp ne ptr %i25, null
  br i1 %i26, label %bb27, label %bb34

bb27:                                             ; preds = %bb23
  %i28 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 10
  %i29 = load ptr, ptr %i28, align 8
  %i30 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 11
  %i31 = load ptr, ptr %i30, align 8
  %i32 = getelementptr inbounds %struct.DState, ptr %i4, i32 0, i32 21
  %i33 = load ptr, ptr %i32, align 8
  call void %i29(ptr noundef %i31, ptr noundef %i33)
  br label %bb34

bb34:                                             ; preds = %bb27, %bb23
  %i35 = getelementptr inbounds %struct.DState, ptr %i4, i32 0, i32 22
  %i36 = load ptr, ptr %i35, align 8
  %i37 = icmp ne ptr %i36, null
  br i1 %i37, label %bb38, label %bb45

bb38:                                             ; preds = %bb34
  %i39 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 10
  %i40 = load ptr, ptr %i39, align 8
  %i41 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 11
  %i42 = load ptr, ptr %i41, align 8
  %i43 = getelementptr inbounds %struct.DState, ptr %i4, i32 0, i32 22
  %i44 = load ptr, ptr %i43, align 8
  call void %i40(ptr noundef %i42, ptr noundef %i44)
  br label %bb45

bb45:                                             ; preds = %bb38, %bb34
  %i46 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 10
  %i47 = load ptr, ptr %i46, align 8
  %i48 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 11
  %i49 = load ptr, ptr %i48, align 8
  %i50 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 8
  %i51 = load ptr, ptr %i50, align 8
  call void %i47(ptr noundef %i49, ptr noundef %i51)
  %i52 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 8
  store ptr null, ptr %i52, align 8
  br label %bb53

bb53:                                             ; preds = %bb7, %bb2, %bb, %bb45
  %.0 = phi i32 [ 0, %bb45 ], [ -2, %bb ], [ -2, %bb2 ], [ -2, %bb7 ]
  ret i32 %.0
}

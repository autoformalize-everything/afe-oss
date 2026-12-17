; BZ2_bzDecompressInit (bzlib.c:492-528), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.DState = type { ptr, i32, i8, i32, i8, i32, i32, i32, i32, i32, i8, i32, i32, i32, i32, i32, [256 x i32], i32, [257 x i32], [257 x i32], ptr, ptr, ptr, i32, i32, i32, i32, i32, [256 x i8], [16 x i8], [256 x i8], [4096 x i8], [16 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [6 x [258 x i32]], [6 x i32], i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, ptr, ptr, ptr }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }


define dso_local i32 @BZ2_bzDecompressInit(ptr noundef %arg, i32 noundef %arg1, i32 noundef %arg2) #0 {
bb:
  %i = call i32 @bz_config_ok()
  %i3 = icmp ne i32 %i, 0
  br i1 %i3, label %bb5, label %bb56

bb5:                                              ; preds = %bb
  %i6 = icmp eq ptr %arg, null
  br i1 %i6, label %bb56, label %bb8

bb8:                                              ; preds = %bb5
  switch i32 %arg2, label %bb56 [
    i32 0, label %bb13
    i32 1, label %bb13
  ]

bb13:                                             ; preds = %bb8, %bb8
  %i14 = icmp slt i32 %arg1, 0
  %i16 = icmp sgt i32 %arg1, 4
  %or.cond = or i1 %i14, %i16
  br i1 %or.cond, label %bb56, label %bb18

bb18:                                             ; preds = %bb13
  %i19 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 9
  %i20 = load ptr, ptr %i19, align 8
  %i21 = icmp eq ptr %i20, null
  br i1 %i21, label %bb22, label %bb24

bb22:                                             ; preds = %bb18
  %i23 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 9
  store ptr @default_bzalloc, ptr %i23, align 8
  br label %bb24

bb24:                                             ; preds = %bb22, %bb18
  %i25 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 10
  %i26 = load ptr, ptr %i25, align 8
  %i27 = icmp eq ptr %i26, null
  br i1 %i27, label %bb28, label %bb30

bb28:                                             ; preds = %bb24
  %i29 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 10
  store ptr @default_bzfree, ptr %i29, align 8
  br label %bb30

bb30:                                             ; preds = %bb28, %bb24
  %i31 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 9
  %i32 = load ptr, ptr %i31, align 8
  %i33 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 11
  %i34 = load ptr, ptr %i33, align 8
  %i35 = call ptr %i32(ptr noundef %i34, i32 noundef 64144, i32 noundef 1)
  %i36 = icmp eq ptr %i35, null
  br i1 %i36, label %bb56, label %bb38

bb38:                                             ; preds = %bb30
  %i39 = getelementptr inbounds %struct.DState, ptr %i35, i32 0, i32 0
  store ptr %arg, ptr %i39, align 8
  %i40 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 8
  store ptr %i35, ptr %i40, align 8
  %i41 = getelementptr inbounds %struct.DState, ptr %i35, i32 0, i32 1
  store i32 10, ptr %i41, align 8
  %i42 = getelementptr inbounds %struct.DState, ptr %i35, i32 0, i32 8
  store i32 0, ptr %i42, align 4
  %i43 = getelementptr inbounds %struct.DState, ptr %i35, i32 0, i32 7
  store i32 0, ptr %i43, align 8
  %i44 = getelementptr inbounds %struct.DState, ptr %i35, i32 0, i32 26
  store i32 0, ptr %i44, align 4
  %i45 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 2
  store i32 0, ptr %i45, align 4
  %i46 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 3
  store i32 0, ptr %i46, align 8
  %i47 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 6
  store i32 0, ptr %i47, align 4
  %i48 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 7
  store i32 0, ptr %i48, align 8
  %i49 = trunc i32 %arg2 to i8
  %i50 = getelementptr inbounds %struct.DState, ptr %i35, i32 0, i32 10
  store i8 %i49, ptr %i50, align 4
  %i51 = getelementptr inbounds %struct.DState, ptr %i35, i32 0, i32 22
  store ptr null, ptr %i51, align 8
  %i52 = getelementptr inbounds %struct.DState, ptr %i35, i32 0, i32 21
  store ptr null, ptr %i52, align 8
  %i53 = getelementptr inbounds %struct.DState, ptr %i35, i32 0, i32 20
  store ptr null, ptr %i53, align 8
  %i54 = getelementptr inbounds %struct.DState, ptr %i35, i32 0, i32 11
  store i32 0, ptr %i54, align 8
  %i55 = getelementptr inbounds %struct.DState, ptr %i35, i32 0, i32 12
  store i32 %arg1, ptr %i55, align 4
  br label %bb56

bb56:                                             ; preds = %bb30, %bb13, %bb8, %bb5, %bb, %bb38
  %.0 = phi i32 [ 0, %bb38 ], [ -9, %bb ], [ -2, %bb5 ], [ -2, %bb8 ], [ -2, %bb13 ], [ -3, %bb30 ]
  ret i32 %.0
}

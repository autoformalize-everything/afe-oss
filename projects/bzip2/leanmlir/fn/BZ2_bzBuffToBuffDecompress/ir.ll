; BZ2_bzBuffToBuffDecompress (bzlib.c:1302-1351), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }


define dso_local i32 @BZ2_bzBuffToBuffDecompress(ptr noundef %arg, ptr noundef %arg1, ptr noundef %arg2, i32 noundef %arg3, i32 noundef %arg4, i32 noundef %arg5) #0 {
bb:
  %i = alloca %struct.bz_stream, align 8
  %i6 = icmp eq ptr %arg, null
  %i8 = icmp eq ptr %arg1, null
  %or.cond = or i1 %i6, %i8
  %i10 = icmp eq ptr %arg2, null
  %or.cond56 = or i1 %or.cond, %i10
  br i1 %or.cond56, label %bb55, label %bb11

bb11:                                             ; preds = %bb
  switch i32 %arg4, label %bb55 [
    i32 0, label %bb15
    i32 1, label %bb15
  ]

bb15:                                             ; preds = %bb11, %bb11
  %i16 = icmp slt i32 %arg5, 0
  %i18 = icmp sgt i32 %arg5, 4
  %or.cond57 = or i1 %i16, %i18
  br i1 %or.cond57, label %bb55, label %bb20

bb20:                                             ; preds = %bb15
  %i21 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 9
  store ptr null, ptr %i21, align 8
  %i22 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 10
  store ptr null, ptr %i22, align 8
  %i23 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 11
  store ptr null, ptr %i23, align 8
  %i24 = call i32 @BZ2_bzDecompressInit(ptr noundef %i, i32 noundef %arg5, i32 noundef %arg4)
  %i25 = icmp ne i32 %i24, 0
  br i1 %i25, label %bb55, label %bb27

bb27:                                             ; preds = %bb20
  %i28 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 0
  store ptr %arg2, ptr %i28, align 8
  %i29 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 4
  store ptr %arg, ptr %i29, align 8
  %i30 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 1
  store i32 %arg3, ptr %i30, align 8
  %i31 = load i32, ptr %arg1, align 4
  %i32 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 5
  store i32 %i31, ptr %i32, align 8
  %i33 = call i32 @BZ2_bzDecompress(ptr noundef %i)
  switch i32 %i33, label %bb53 [
    i32 0, label %bb45
    i32 4, label %bb39
  ]

bb39:                                             ; preds = %bb27
  %i40 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 5
  %i41 = load i32, ptr %i40, align 8
  %i42 = load i32, ptr %arg1, align 4
  %i43 = sub i32 %i42, %i41
  store i32 %i43, ptr %arg1, align 4
  %i44 = call i32 @BZ2_bzDecompressEnd(ptr noundef %i)
  br label %bb55

bb45:                                             ; preds = %bb27
  %i46 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 5
  %i47 = load i32, ptr %i46, align 8
  %i48 = icmp ugt i32 %i47, 0
  br i1 %i48, label %bb49, label %bb51

bb49:                                             ; preds = %bb45
  %i50 = call i32 @BZ2_bzDecompressEnd(ptr noundef %i)
  br label %bb55

bb51:                                             ; preds = %bb45
  %i52 = call i32 @BZ2_bzDecompressEnd(ptr noundef %i)
  br label %bb55

bb53:                                             ; preds = %bb27
  %i54 = call i32 @BZ2_bzDecompressEnd(ptr noundef %i)
  br label %bb55

bb55:                                             ; preds = %bb20, %bb, %bb15, %bb11, %bb53, %bb51, %bb49, %bb39
  %.0 = phi i32 [ -7, %bb49 ], [ -8, %bb51 ], [ %i33, %bb53 ], [ 0, %bb39 ], [ -2, %bb11 ], [ -2, %bb15 ], [ -2, %bb ], [ %i24, %bb20 ]
  ret i32 %.0
}

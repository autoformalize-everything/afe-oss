; BZ2_bzBuffToBuffCompress (bzlib.c:1250-1298), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }


define dso_local i32 @BZ2_bzBuffToBuffCompress(ptr noundef %arg, ptr noundef %arg2, ptr noundef %arg3, i32 noundef %arg4, i32 noundef %arg5, i32 noundef %arg6, i32 noundef %arg7) #0 {
bb:
  %i = alloca %struct.bz_stream, align 8
  %i8 = icmp eq ptr %arg, null
  %i10 = icmp eq ptr %arg2, null
  %or.cond = or i1 %i8, %i10
  %i12 = icmp eq ptr %arg3, null
  %or.cond59 = or i1 %or.cond, %i12
  %i14 = icmp slt i32 %arg5, 1
  %or.cond60 = or i1 %or.cond59, %i14
  %i16 = icmp sgt i32 %arg5, 9
  %or.cond61 = or i1 %or.cond60, %i16
  %i18 = icmp slt i32 %arg6, 0
  %or.cond62 = or i1 %or.cond61, %i18
  %i20 = icmp sgt i32 %arg6, 4
  %or.cond63 = or i1 %or.cond62, %i20
  %i22 = icmp slt i32 %arg7, 0
  %or.cond64 = or i1 %or.cond63, %i22
  %i24 = icmp sgt i32 %arg7, 250
  %or.cond65 = or i1 %or.cond64, %i24
  br i1 %or.cond65, label %bb58, label %bb26

bb26:                                             ; preds = %bb
  %i27 = icmp eq i32 %arg7, 0
  %spec.select = select i1 %i27, i32 30, i32 %arg7
  %i30 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 9
  store ptr null, ptr %i30, align 8
  %i31 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 10
  store ptr null, ptr %i31, align 8
  %i32 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 11
  store ptr null, ptr %i32, align 8
  %i33 = call i32 @BZ2_bzCompressInit(ptr noundef %i, i32 noundef %arg5, i32 noundef %arg6, i32 noundef %spec.select)
  %i34 = icmp ne i32 %i33, 0
  br i1 %i34, label %bb58, label %bb36

bb36:                                             ; preds = %bb26
  %i37 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 0
  store ptr %arg3, ptr %i37, align 8
  %i38 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 4
  store ptr %arg, ptr %i38, align 8
  %i39 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 1
  store i32 %arg4, ptr %i39, align 8
  %i40 = load i32, ptr %arg2, align 4
  %i41 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 5
  store i32 %i40, ptr %i41, align 8
  %i42 = call i32 @BZ2_bzCompress(ptr noundef %i, i32 noundef 2)
  switch i32 %i42, label %bb56 [
    i32 3, label %bb54
    i32 4, label %bb48
  ]

bb48:                                             ; preds = %bb36
  %i49 = getelementptr inbounds %struct.bz_stream, ptr %i, i32 0, i32 5
  %i50 = load i32, ptr %i49, align 8
  %i51 = load i32, ptr %arg2, align 4
  %i52 = sub i32 %i51, %i50
  store i32 %i52, ptr %arg2, align 4
  %i53 = call i32 @BZ2_bzCompressEnd(ptr noundef %i)
  br label %bb58

bb54:                                             ; preds = %bb36
  %i55 = call i32 @BZ2_bzCompressEnd(ptr noundef %i)
  br label %bb58

bb56:                                             ; preds = %bb36
  %i57 = call i32 @BZ2_bzCompressEnd(ptr noundef %i)
  br label %bb58

bb58:                                             ; preds = %bb26, %bb, %bb56, %bb54, %bb48
  %.0 = phi i32 [ -8, %bb54 ], [ %i42, %bb56 ], [ 0, %bb48 ], [ -2, %bb ], [ %i33, %bb26 ]
  ret i32 %.0
}

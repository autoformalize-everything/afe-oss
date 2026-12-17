; BZ2_bzReadClose (bzlib.c:1146-1160), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.bzFile = type { ptr, [5000 x i8], i32, i8, %struct.bz_stream, i32, i8 }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }


define dso_local void @BZ2_bzReadClose(ptr noundef %arg, ptr noundef %arg1) #0 {
bb:
  %i = icmp ne ptr %arg, null
  br i1 %i, label %bb2, label %bb3

bb2:                                              ; preds = %bb
  store i32 0, ptr %arg, align 4
  br label %bb3

bb3:                                              ; preds = %bb2, %bb
  %magicptr = ptrtoint ptr %arg1 to i64
  %cond = icmp eq i64 %magicptr, 0
  br i1 %cond, label %bb9, label %bb5

bb5:                                              ; preds = %bb3
  %i6 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 0, ptr %i6, align 8
  %i18 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 3
  %i19 = load i8, ptr %i18, align 4
  %i20 = icmp ne i8 %i19, 0
  br i1 %i20, label %bb21, label %bb29

bb9:                                              ; preds = %bb3
  %i10 = icmp ne ptr %arg, null
  br i1 %i10, label %bb11, label %bb12

bb11:                                             ; preds = %bb9
  store i32 0, ptr %arg, align 4
  br label %bb12

bb12:                                             ; preds = %bb11, %bb9
  %i13 = icmp ne ptr %arg1, null
  br i1 %i13, label %bb14, label %bb37

bb14:                                             ; preds = %bb12
  %i15 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 0, ptr %i15, align 8
  br label %bb37

bb21:                                             ; preds = %bb5
  %i22 = icmp ne ptr %arg, null
  br i1 %i22, label %bb23, label %bb24

bb23:                                             ; preds = %bb21
  store i32 -1, ptr %arg, align 4
  br label %bb24

bb24:                                             ; preds = %bb23, %bb21
  %i25 = icmp ne ptr %arg1, null
  br i1 %i25, label %bb26, label %bb37

bb26:                                             ; preds = %bb24
  %i27 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -1, ptr %i27, align 8
  br label %bb37

bb29:                                             ; preds = %bb5
  %i30 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 6
  %i31 = load i8, ptr %i30, align 4
  %i32 = icmp ne i8 %i31, 0
  br i1 %i32, label %bb33, label %bb36

bb33:                                             ; preds = %bb29
  %i34 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i35 = call i32 @BZ2_bzDecompressEnd(ptr noundef %i34)
  br label %bb36

bb36:                                             ; preds = %bb33, %bb29
  call void @free(ptr noundef %arg1) #8
  br label %bb37

bb37:                                             ; preds = %bb24, %bb26, %bb12, %bb14, %bb36
  ret void
}

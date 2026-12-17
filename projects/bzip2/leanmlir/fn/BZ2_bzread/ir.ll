; BZ2_bzread (bzlib.c:1481-1491), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.bzFile = type { ptr, [5000 x i8], i32, i8, %struct.bz_stream, i32, i8 }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }


define dso_local i32 @BZ2_bzread(ptr noundef %arg, ptr noundef %arg1, i32 noundef %arg2) #0 {
bb:
  %i = alloca i32, align 4
  %i3 = getelementptr inbounds %struct.bzFile, ptr %arg, i32 0, i32 5
  %i4 = load i32, ptr %i3, align 8
  %i5 = icmp eq i32 %i4, 4
  br i1 %i5, label %bb16, label %bb7

bb7:                                              ; preds = %bb
  %i8 = call i32 @BZ2_bzRead(ptr noundef %i, ptr noundef %arg, ptr noundef %arg1, i32 noundef %arg2)
  %i9 = load i32, ptr %i, align 4
  %i10 = icmp eq i32 %i9, 0
  %i12 = load i32, ptr %i, align 4
  %i13 = icmp eq i32 %i12, 4
  %or.cond = select i1 %i10, i1 true, i1 %i13
  %spec.select = select i1 %or.cond, i32 %i8, i32 -1
  br label %bb16

bb16:                                             ; preds = %bb7, %bb
  %.0 = phi i32 [ 0, %bb ], [ %spec.select, %bb7 ]
  ret i32 %.0
}

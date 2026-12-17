; BZ2_bsInitWrite (compress.c:37-41), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }


define dso_local void @BZ2_bsInitWrite(ptr noundef %arg) #0 {
bb:
  %i = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 25
  store i32 0, ptr %i, align 4
  %i1 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 24
  store i32 0, ptr %i1, align 8
  ret void
}

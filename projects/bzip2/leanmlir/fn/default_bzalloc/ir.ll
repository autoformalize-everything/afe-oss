; default_bzalloc (bzlib.c:101-106), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define internal ptr @default_bzalloc(ptr noundef %arg, i32 noundef %arg1, i32 noundef %arg2) #0 {
bb:
  %i = mul nsw i32 %arg1, %arg2
  %i3 = sext i32 %i to i64
  %i4 = call noalias ptr @malloc(i64 noundef %i3) #10
  ret ptr %i4
}

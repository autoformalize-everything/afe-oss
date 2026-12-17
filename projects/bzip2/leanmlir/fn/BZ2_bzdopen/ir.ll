; BZ2_bzdopen (bzlib.c:1472-1477), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define dso_local ptr @BZ2_bzdopen(i32 noundef %arg, ptr noundef %arg1) #0 {
bb:
  %i = call ptr @bzopen_or_bzdopen(ptr noundef null, i32 noundef %arg, ptr noundef %arg1, i32 noundef 1)
  ret ptr %i
}

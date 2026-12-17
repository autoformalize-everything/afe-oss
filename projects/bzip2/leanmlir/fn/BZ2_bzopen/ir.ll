; BZ2_bzopen (bzlib.c:1463-1468), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define dso_local ptr @BZ2_bzopen(ptr noundef %arg, ptr noundef %arg1) #0 {
bb:
  %i = call ptr @bzopen_or_bzdopen(ptr noundef %arg, i32 noundef -1, ptr noundef %arg1, i32 noundef 0)
  ret ptr %i
}

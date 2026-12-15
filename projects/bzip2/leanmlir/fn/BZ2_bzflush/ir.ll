; BZ2_bzflush (bzlib.c:1509-1513), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define dso_local i32 @BZ2_bzflush(ptr noundef %arg) #0 {
bb:
  ret i32 0
}

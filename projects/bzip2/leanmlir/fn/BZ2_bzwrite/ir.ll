; BZ2_bzwrite (bzlib.c:1495-1505), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define dso_local i32 @BZ2_bzwrite(ptr noundef %arg, ptr noundef %arg1, i32 noundef %arg2) #0 {
bb:
  %i = alloca i32, align 4
  call void @BZ2_bzWrite(ptr noundef %i, ptr noundef %arg, ptr noundef %arg1, i32 noundef %arg2)
  %i3 = load i32, ptr %i, align 4
  %i4 = icmp eq i32 %i3, 0
  %arg2. = select i1 %i4, i32 %arg2, i32 -1
  ret i32 %arg2.
}

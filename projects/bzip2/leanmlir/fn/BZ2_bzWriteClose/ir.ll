; BZ2_bzWriteClose (bzlib.c:1009-1018), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define dso_local void @BZ2_bzWriteClose(ptr noundef %arg, ptr noundef %arg1, i32 noundef %arg2, ptr noundef %arg3, ptr noundef %arg4) #0 {
bb:
  call void @BZ2_bzWriteClose64(ptr noundef %arg, ptr noundef %arg1, i32 noundef %arg2, ptr noundef %arg3, ptr noundef null, ptr noundef %arg4, ptr noundef null)
  ret void
}

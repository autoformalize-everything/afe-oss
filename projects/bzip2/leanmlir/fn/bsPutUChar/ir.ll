; bsPutUChar (compress.c:93-97), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define internal void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext %arg1) #0 {
bb:
  %i = zext i8 %arg1 to i32
  call void @bsW(ptr noundef %arg, i32 noundef 8, i32 noundef %i)
  ret void
}

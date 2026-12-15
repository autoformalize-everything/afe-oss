; bsPutUInt32 (compress.c:82-89), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define internal void @bsPutUInt32(ptr noundef %arg, i32 noundef %arg1) #0 {
bb:
  %i = lshr i32 %arg1, 24
  %i2 = zext i32 %i to i64
  %i3 = and i64 %i2, 255
  %i4 = trunc i64 %i3 to i32
  call void @bsW(ptr noundef %arg, i32 noundef 8, i32 noundef %i4)
  %i5 = lshr i32 %arg1, 16
  %i6 = zext i32 %i5 to i64
  %i7 = and i64 %i6, 255
  %i8 = trunc i64 %i7 to i32
  call void @bsW(ptr noundef %arg, i32 noundef 8, i32 noundef %i8)
  %i9 = lshr i32 %arg1, 8
  %i10 = zext i32 %i9 to i64
  %i11 = and i64 %i10, 255
  %i12 = trunc i64 %i11 to i32
  call void @bsW(ptr noundef %arg, i32 noundef 8, i32 noundef %i12)
  %i13 = zext i32 %arg1 to i64
  %i14 = and i64 %i13, 255
  %i15 = trunc i64 %i14 to i32
  call void @bsW(ptr noundef %arg, i32 noundef 8, i32 noundef %i15)
  ret void
}

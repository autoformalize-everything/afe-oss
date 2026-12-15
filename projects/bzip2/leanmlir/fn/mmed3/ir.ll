; mmed3 (blocksort.c:581-592), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define internal zeroext i8 @mmed3(i8 noundef zeroext %arg, i8 noundef zeroext %arg2, i8 noundef zeroext %arg3) #0 {
bb:
  %i = zext i8 %arg to i32
  %i4 = zext i8 %arg2 to i32
  %i5 = icmp sgt i32 %i, %i4
  %spec.select = select i1 %i5, i8 %arg, i8 %arg2
  %spec.select18 = select i1 %i5, i8 %arg2, i8 %arg
  %i8 = zext i8 %spec.select to i32
  %i9 = zext i8 %arg3 to i32
  %i10 = icmp sgt i32 %i8, %i9
  %i12 = zext i8 %spec.select18 to i32
  %i13 = zext i8 %arg3 to i32
  %i14 = icmp sgt i32 %i12, %i13
  %spec.select19 = select i1 %i14, i8 %spec.select18, i8 %arg3
  %.2 = select i1 %i10, i8 %spec.select19, i8 %spec.select
  ret i8 %.2
}

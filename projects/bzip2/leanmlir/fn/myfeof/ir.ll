; myfeof (bzlib.c:906-912), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define internal zeroext i8 @myfeof(ptr noundef %arg) #0 {
bb:
  %i = call i32 @fgetc(ptr noundef %arg)
  %i1 = icmp eq i32 %i, -1
  br i1 %i1, label %bb5, label %bb3

bb3:                                              ; preds = %bb
  %i4 = call i32 @ungetc(i32 noundef %i, ptr noundef %arg)
  br label %bb5

bb5:                                              ; preds = %bb, %bb3
  %.0 = phi i8 [ 0, %bb3 ], [ 1, %bb ]
  ret i8 %.0
}

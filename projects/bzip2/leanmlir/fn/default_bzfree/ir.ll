; default_bzfree (bzlib.c:108-112), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define internal void @default_bzfree(ptr noundef %arg, ptr noundef %arg1) #0 {
bb:
  %i = icmp ne ptr %arg1, null
  br i1 %i, label %bb2, label %bb3

bb2:                                              ; preds = %bb
  call void @free(ptr noundef %arg1) #8
  br label %bb3

bb3:                                              ; preds = %bb2, %bb
  ret void
}

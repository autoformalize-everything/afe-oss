; flush_RL (bzlib.c:251-256), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }


define internal void @flush_RL(ptr noundef %arg) #0 {
bb:
  %i = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  %i1 = load i32, ptr %i, align 4
  %i2 = icmp ult i32 %i1, 256
  br i1 %i2, label %bb3, label %bb4

bb3:                                              ; preds = %bb
  call void @add_pair_to_block(ptr noundef %arg)
  br label %bb4

bb4:                                              ; preds = %bb3, %bb
  call void @init_RL(ptr noundef %arg)
  ret void
}

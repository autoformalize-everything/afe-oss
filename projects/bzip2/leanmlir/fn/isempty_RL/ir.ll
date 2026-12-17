; isempty_RL (bzlib.c:138-144), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }


define internal zeroext i8 @isempty_RL(ptr noundef %arg) #0 {
bb:
  %i = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 13
  %i1 = load i32, ptr %i, align 4
  %i2 = icmp ult i32 %i1, 256
  br i1 %i2, label %bb3, label %bb8

bb3:                                              ; preds = %bb
  %i4 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 14
  %i5 = load i32, ptr %i4, align 8
  %i6 = icmp sgt i32 %i5, 0
  br i1 %i6, label %bb9, label %bb8

bb8:                                              ; preds = %bb3, %bb
  br label %bb9

bb9:                                              ; preds = %bb3, %bb8
  %.0 = phi i8 [ 1, %bb8 ], [ 0, %bb3 ]
  ret i8 %.0
}

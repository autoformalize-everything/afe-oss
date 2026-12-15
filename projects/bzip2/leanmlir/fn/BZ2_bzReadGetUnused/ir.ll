; BZ2_bzReadGetUnused (bzlib.c:1224-1241), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.bzFile = type { ptr, [5000 x i8], i32, i8, %struct.bz_stream, i32, i8 }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }


define dso_local void @BZ2_bzReadGetUnused(ptr noundef %arg, ptr noundef %arg1, ptr noundef %arg2, ptr noundef %arg3) #0 {
bb:
  %i = icmp eq ptr %arg1, null
  br i1 %i, label %bb4, label %bb12

bb4:                                              ; preds = %bb
  %i5 = icmp ne ptr %arg, null
  br i1 %i5, label %bb6, label %bb7

bb6:                                              ; preds = %bb4
  store i32 -2, ptr %arg, align 4
  br label %bb7

bb7:                                              ; preds = %bb6, %bb4
  %i8 = icmp ne ptr %arg1, null
  br i1 %i8, label %bb9, label %bb50

bb9:                                              ; preds = %bb7
  %i10 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -2, ptr %i10, align 8
  br label %bb50

bb12:                                             ; preds = %bb
  %i13 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  %i14 = load i32, ptr %i13, align 8
  %i15 = icmp ne i32 %i14, 4
  br i1 %i15, label %bb16, label %bb24

bb16:                                             ; preds = %bb12
  %i17 = icmp ne ptr %arg, null
  br i1 %i17, label %bb18, label %bb19

bb18:                                             ; preds = %bb16
  store i32 -1, ptr %arg, align 4
  br label %bb19

bb19:                                             ; preds = %bb18, %bb16
  %i20 = icmp ne ptr %arg1, null
  br i1 %i20, label %bb21, label %bb50

bb21:                                             ; preds = %bb19
  %i22 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -1, ptr %i22, align 8
  br label %bb50

bb24:                                             ; preds = %bb12
  %i25 = icmp eq ptr %arg2, null
  %i27 = icmp eq ptr %arg3, null
  %or.cond = or i1 %i25, %i27
  br i1 %or.cond, label %bb28, label %bb36

bb28:                                             ; preds = %bb24
  %i29 = icmp ne ptr %arg, null
  br i1 %i29, label %bb30, label %bb31

bb30:                                             ; preds = %bb28
  store i32 -2, ptr %arg, align 4
  br label %bb31

bb31:                                             ; preds = %bb30, %bb28
  %i32 = icmp ne ptr %arg1, null
  br i1 %i32, label %bb33, label %bb50

bb33:                                             ; preds = %bb31
  %i34 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -2, ptr %i34, align 8
  br label %bb50

bb36:                                             ; preds = %bb24
  %i37 = icmp ne ptr %arg, null
  br i1 %i37, label %bb38, label %bb39

bb38:                                             ; preds = %bb36
  store i32 0, ptr %arg, align 4
  br label %bb39

bb39:                                             ; preds = %bb38, %bb36
  %i40 = icmp ne ptr %arg1, null
  br i1 %i40, label %bb41, label %bb43

bb41:                                             ; preds = %bb39
  %i42 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 0, ptr %i42, align 8
  br label %bb43

bb43:                                             ; preds = %bb41, %bb39
  %i44 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i45 = getelementptr inbounds %struct.bz_stream, ptr %i44, i32 0, i32 1
  %i46 = load i32, ptr %i45, align 8
  store i32 %i46, ptr %arg3, align 4
  %i47 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i48 = getelementptr inbounds %struct.bz_stream, ptr %i47, i32 0, i32 0
  %i49 = load ptr, ptr %i48, align 8
  store ptr %i49, ptr %arg2, align 8
  br label %bb50

bb50:                                             ; preds = %bb31, %bb33, %bb19, %bb21, %bb7, %bb9, %bb43
  ret void
}

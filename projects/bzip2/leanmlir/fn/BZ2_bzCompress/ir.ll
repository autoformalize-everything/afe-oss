; BZ2_bzCompress (bzlib.c:407-464), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }


define dso_local i32 @BZ2_bzCompress(ptr noundef %arg, i32 noundef %arg1) #0 {
bb:
  %i = icmp eq ptr %arg, null
  br i1 %i, label %bb103, label %bb3

bb3:                                              ; preds = %bb
  %i4 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 8
  %i5 = load ptr, ptr %i4, align 8
  %i6 = icmp eq ptr %i5, null
  br i1 %i6, label %bb103, label %bb8

bb8:                                              ; preds = %bb3
  %i9 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 0
  %i10 = load ptr, ptr %i9, align 8
  %i11 = icmp ne ptr %i10, %arg
  br i1 %i11, label %bb103, label %bb14

bb14:                                             ; preds = %bb8, %bb35, %bb28
  %i15 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 1
  %i16 = load i32, ptr %i15, align 8
  switch i32 %i16, label %bb102 [
    i32 1, label %bb103
    i32 2, label %bb18
    i32 3, label %bb41
    i32 4, label %bb70
  ]

bb18:                                             ; preds = %bb14
  switch i32 %arg1, label %bb103 [
    i32 0, label %bb20
    i32 1, label %bb28
    i32 2, label %bb35
  ]

bb20:                                             ; preds = %bb18
  %i21 = call zeroext i8 @handle_compress(ptr noundef %arg)
  %i22 = zext i8 %i21 to i32
  %i23 = icmp ne i32 %i22, 0
  %i24 = zext i1 %i23 to i64
  %i25 = select i1 %i23, i32 1, i32 -2
  br label %bb103

bb28:                                             ; preds = %bb18
  %i29 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 1
  %i30 = load i32, ptr %i29, align 8
  %i31 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 3
  store i32 %i30, ptr %i31, align 8
  %i32 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 1
  store i32 3, ptr %i32, align 8
  br label %bb14

bb35:                                             ; preds = %bb18
  %i36 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 1
  %i37 = load i32, ptr %i36, align 8
  %i38 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 3
  store i32 %i37, ptr %i38, align 8
  %i39 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 1
  store i32 4, ptr %i39, align 8
  br label %bb14

bb41:                                             ; preds = %bb14
  %i42 = icmp ne i32 %arg1, 1
  br i1 %i42, label %bb103, label %bb44

bb44:                                             ; preds = %bb41
  %i45 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 3
  %i46 = load i32, ptr %i45, align 8
  %i47 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 0
  %i48 = load ptr, ptr %i47, align 8
  %i49 = getelementptr inbounds %struct.bz_stream, ptr %i48, i32 0, i32 1
  %i50 = load i32, ptr %i49, align 8
  %i51 = icmp ne i32 %i46, %i50
  br i1 %i51, label %bb103, label %bb53

bb53:                                             ; preds = %bb44
  %i54 = call zeroext i8 @handle_compress(ptr noundef %arg)
  %i55 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 3
  %i56 = load i32, ptr %i55, align 8
  %i57 = icmp ugt i32 %i56, 0
  br i1 %i57, label %bb103, label %bb58

bb58:                                             ; preds = %bb53
  %i59 = call zeroext i8 @isempty_RL(ptr noundef %i5)
  %i60 = icmp ne i8 %i59, 0
  br i1 %i60, label %bb61, label %bb103

bb61:                                             ; preds = %bb58
  %i62 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 20
  %i63 = load i32, ptr %i62, align 8
  %i64 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 19
  %i65 = load i32, ptr %i64, align 4
  %i66 = icmp slt i32 %i63, %i65
  br i1 %i66, label %bb103, label %bb68

bb68:                                             ; preds = %bb61
  %i69 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 1
  store i32 2, ptr %i69, align 8
  br label %bb103

bb70:                                             ; preds = %bb14
  %i71 = icmp ne i32 %arg1, 2
  br i1 %i71, label %bb103, label %bb73

bb73:                                             ; preds = %bb70
  %i74 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 3
  %i75 = load i32, ptr %i74, align 8
  %i76 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 0
  %i77 = load ptr, ptr %i76, align 8
  %i78 = getelementptr inbounds %struct.bz_stream, ptr %i77, i32 0, i32 1
  %i79 = load i32, ptr %i78, align 8
  %i80 = icmp ne i32 %i75, %i79
  br i1 %i80, label %bb103, label %bb82

bb82:                                             ; preds = %bb73
  %i83 = call zeroext i8 @handle_compress(ptr noundef %arg)
  %i84 = icmp ne i8 %i83, 0
  br i1 %i84, label %bb86, label %bb103

bb86:                                             ; preds = %bb82
  %i87 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 3
  %i88 = load i32, ptr %i87, align 8
  %i89 = icmp ugt i32 %i88, 0
  br i1 %i89, label %bb103, label %bb90

bb90:                                             ; preds = %bb86
  %i91 = call zeroext i8 @isempty_RL(ptr noundef %i5)
  %i92 = icmp ne i8 %i91, 0
  br i1 %i92, label %bb93, label %bb103

bb93:                                             ; preds = %bb90
  %i94 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 20
  %i95 = load i32, ptr %i94, align 8
  %i96 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 19
  %i97 = load i32, ptr %i96, align 4
  %i98 = icmp slt i32 %i95, %i97
  br i1 %i98, label %bb103, label %bb100

bb100:                                            ; preds = %bb93
  %i101 = getelementptr inbounds %struct.EState, ptr %i5, i32 0, i32 1
  store i32 1, ptr %i101, align 8
  br label %bb103

bb102:                                            ; preds = %bb14
  br label %bb103

bb103:                                            ; preds = %bb86, %bb90, %bb93, %bb82, %bb73, %bb70, %bb53, %bb58, %bb61, %bb44, %bb41, %bb18, %bb14, %bb8, %bb3, %bb, %bb102, %bb100, %bb68, %bb20
  %.0 = phi i32 [ 0, %bb102 ], [ 4, %bb100 ], [ 1, %bb68 ], [ %i25, %bb20 ], [ -2, %bb ], [ -2, %bb3 ], [ -2, %bb8 ], [ -1, %bb14 ], [ -2, %bb18 ], [ -1, %bb41 ], [ -1, %bb44 ], [ 2, %bb61 ], [ 2, %bb58 ], [ 2, %bb53 ], [ -1, %bb70 ], [ -1, %bb73 ], [ -1, %bb82 ], [ 3, %bb93 ], [ 3, %bb90 ], [ 3, %bb86 ]
  ret i32 %.0
}

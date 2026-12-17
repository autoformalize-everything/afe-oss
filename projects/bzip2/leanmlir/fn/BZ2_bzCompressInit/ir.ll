; BZ2_bzCompressInit (bzlib.c:148-211), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }


define dso_local i32 @BZ2_bzCompressInit(ptr noundef %arg, i32 noundef %arg2, i32 noundef %arg3, i32 noundef %arg4) #0 {
bb:
  %i = call i32 @bz_config_ok()
  %i5 = icmp ne i32 %i, 0
  br i1 %i5, label %bb7, label %bb150

bb7:                                              ; preds = %bb
  %i8 = icmp eq ptr %arg, null
  %i10 = icmp slt i32 %arg2, 1
  %or.cond = or i1 %i8, %i10
  %i12 = icmp sgt i32 %arg2, 9
  %or.cond151 = or i1 %or.cond, %i12
  %i14 = icmp slt i32 %arg4, 0
  %or.cond152 = or i1 %or.cond151, %i14
  %i16 = icmp sgt i32 %arg4, 250
  %or.cond153 = or i1 %or.cond152, %i16
  br i1 %or.cond153, label %bb150, label %bb18

bb18:                                             ; preds = %bb7
  %i19 = icmp eq i32 %arg4, 0
  %spec.select = select i1 %i19, i32 30, i32 %arg4
  %i22 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 9
  %i23 = load ptr, ptr %i22, align 8
  %i24 = icmp eq ptr %i23, null
  br i1 %i24, label %bb25, label %bb27

bb25:                                             ; preds = %bb18
  %i26 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 9
  store ptr @default_bzalloc, ptr %i26, align 8
  br label %bb27

bb27:                                             ; preds = %bb25, %bb18
  %i28 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 10
  %i29 = load ptr, ptr %i28, align 8
  %i30 = icmp eq ptr %i29, null
  br i1 %i30, label %bb31, label %bb33

bb31:                                             ; preds = %bb27
  %i32 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 10
  store ptr @default_bzfree, ptr %i32, align 8
  br label %bb33

bb33:                                             ; preds = %bb31, %bb27
  %i34 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 9
  %i35 = load ptr, ptr %i34, align 8
  %i36 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 11
  %i37 = load ptr, ptr %i36, align 8
  %i38 = call ptr %i35(ptr noundef %i37, i32 noundef 55768, i32 noundef 1)
  %i39 = icmp eq ptr %i38, null
  br i1 %i39, label %bb150, label %bb41

bb41:                                             ; preds = %bb33
  %i42 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 0
  store ptr %arg, ptr %i42, align 8
  %i43 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 4
  store ptr null, ptr %i43, align 8
  %i44 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 5
  store ptr null, ptr %i44, align 8
  %i45 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 6
  store ptr null, ptr %i45, align 8
  %i46 = mul nsw i32 100000, %arg2
  %i47 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 9
  %i48 = load ptr, ptr %i47, align 8
  %i49 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 11
  %i50 = load ptr, ptr %i49, align 8
  %i51 = sext i32 %i46 to i64
  %i52 = mul i64 %i51, 4
  %i53 = trunc i64 %i52 to i32
  %i54 = call ptr %i48(ptr noundef %i50, i32 noundef %i53, i32 noundef 1)
  %i55 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 4
  store ptr %i54, ptr %i55, align 8
  %i56 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 9
  %i57 = load ptr, ptr %i56, align 8
  %i58 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 11
  %i59 = load ptr, ptr %i58, align 8
  %i60 = add nsw i32 %i46, 34
  %i61 = sext i32 %i60 to i64
  %i62 = mul i64 %i61, 4
  %i63 = trunc i64 %i62 to i32
  %i64 = call ptr %i57(ptr noundef %i59, i32 noundef %i63, i32 noundef 1)
  %i65 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 5
  store ptr %i64, ptr %i65, align 8
  %i66 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 9
  %i67 = load ptr, ptr %i66, align 8
  %i68 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 11
  %i69 = load ptr, ptr %i68, align 8
  %i70 = call ptr %i67(ptr noundef %i69, i32 noundef 262148, i32 noundef 1)
  %i71 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 6
  store ptr %i70, ptr %i71, align 8
  %i72 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 4
  %i73 = load ptr, ptr %i72, align 8
  %i74 = icmp eq ptr %i73, null
  br i1 %i74, label %bb83, label %bb75

bb75:                                             ; preds = %bb41
  %i76 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 5
  %i77 = load ptr, ptr %i76, align 8
  %i78 = icmp eq ptr %i77, null
  br i1 %i78, label %bb83, label %bb79

bb79:                                             ; preds = %bb75
  %i80 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 6
  %i81 = load ptr, ptr %i80, align 8
  %i82 = icmp eq ptr %i81, null
  br i1 %i82, label %bb83, label %bb124

bb83:                                             ; preds = %bb79, %bb75, %bb41
  %i84 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 4
  %i85 = load ptr, ptr %i84, align 8
  %i86 = icmp ne ptr %i85, null
  br i1 %i86, label %bb87, label %bb94

bb87:                                             ; preds = %bb83
  %i88 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 10
  %i89 = load ptr, ptr %i88, align 8
  %i90 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 11
  %i91 = load ptr, ptr %i90, align 8
  %i92 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 4
  %i93 = load ptr, ptr %i92, align 8
  call void %i89(ptr noundef %i91, ptr noundef %i93)
  br label %bb94

bb94:                                             ; preds = %bb87, %bb83
  %i95 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 5
  %i96 = load ptr, ptr %i95, align 8
  %i97 = icmp ne ptr %i96, null
  br i1 %i97, label %bb98, label %bb105

bb98:                                             ; preds = %bb94
  %i99 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 10
  %i100 = load ptr, ptr %i99, align 8
  %i101 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 11
  %i102 = load ptr, ptr %i101, align 8
  %i103 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 5
  %i104 = load ptr, ptr %i103, align 8
  call void %i100(ptr noundef %i102, ptr noundef %i104)
  br label %bb105

bb105:                                            ; preds = %bb98, %bb94
  %i106 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 6
  %i107 = load ptr, ptr %i106, align 8
  %i108 = icmp ne ptr %i107, null
  br i1 %i108, label %bb109, label %bb116

bb109:                                            ; preds = %bb105
  %i110 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 10
  %i111 = load ptr, ptr %i110, align 8
  %i112 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 11
  %i113 = load ptr, ptr %i112, align 8
  %i114 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 6
  %i115 = load ptr, ptr %i114, align 8
  call void %i111(ptr noundef %i113, ptr noundef %i115)
  br label %bb116

bb116:                                            ; preds = %bb109, %bb105
  %i117 = icmp ne ptr %i38, null
  br i1 %i117, label %bb118, label %bb150

bb118:                                            ; preds = %bb116
  %i119 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 10
  %i120 = load ptr, ptr %i119, align 8
  %i121 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 11
  %i122 = load ptr, ptr %i121, align 8
  call void %i120(ptr noundef %i122, ptr noundef %i38)
  br label %bb150

bb124:                                            ; preds = %bb79
  %i125 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 29
  store i32 0, ptr %i125, align 4
  %i126 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 2
  store i32 2, ptr %i126, align 4
  %i127 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 1
  store i32 2, ptr %i127, align 8
  %i128 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 27
  store i32 0, ptr %i128, align 4
  %i129 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 30
  store i32 %arg2, ptr %i129, align 8
  %i130 = mul nsw i32 100000, %arg2
  %i131 = sub nsw i32 %i130, 19
  %i132 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 18
  store i32 %i131, ptr %i132, align 8
  %i133 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 28
  store i32 %arg3, ptr %i133, align 8
  %i134 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 12
  store i32 %spec.select, ptr %i134, align 8
  %i135 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 5
  %i136 = load ptr, ptr %i135, align 8
  %i137 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 9
  store ptr %i136, ptr %i137, align 8
  %i138 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 4
  %i139 = load ptr, ptr %i138, align 8
  %i140 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 10
  store ptr %i139, ptr %i140, align 8
  %i141 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 11
  store ptr null, ptr %i141, align 8
  %i142 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 4
  %i143 = load ptr, ptr %i142, align 8
  %i144 = getelementptr inbounds %struct.EState, ptr %i38, i32 0, i32 8
  store ptr %i143, ptr %i144, align 8
  %i145 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 8
  store ptr %i38, ptr %i145, align 8
  %i146 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 2
  store i32 0, ptr %i146, align 4
  %i147 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 3
  store i32 0, ptr %i147, align 8
  %i148 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 6
  store i32 0, ptr %i148, align 4
  %i149 = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 7
  store i32 0, ptr %i149, align 8
  call void @init_RL(ptr noundef %i38)
  call void @prepare_new_block(ptr noundef %i38)
  br label %bb150

bb150:                                            ; preds = %bb116, %bb118, %bb33, %bb7, %bb, %bb124
  %.0 = phi i32 [ 0, %bb124 ], [ -9, %bb ], [ -2, %bb7 ], [ -3, %bb33 ], [ -3, %bb118 ], [ -3, %bb116 ]
  ret i32 %.0
}

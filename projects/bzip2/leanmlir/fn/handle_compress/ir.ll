; handle_compress (bzlib.c:360-403), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }


define internal zeroext i8 @handle_compress(ptr noundef %arg) #0 {
bb:
  %i = getelementptr inbounds %struct.bz_stream, ptr %arg, i32 0, i32 8
  %i4 = load ptr, ptr %i, align 8
  br label %bb5

bb5:                                              ; preds = %bb91, %bb
  %.01 = phi i8 [ 0, %bb ], [ %.12, %bb91 ]
  %.0 = phi i8 [ 0, %bb ], [ %.1, %bb91 ]
  %i6 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 2
  %i7 = load i32, ptr %i6, align 4
  %i8 = icmp eq i32 %i7, 1
  br i1 %i8, label %bb9, label %bb49

bb9:                                              ; preds = %bb5
  %i10 = call zeroext i8 @copy_output_until_stop(ptr noundef %i4)
  %i11 = zext i8 %i10 to i32
  %i12 = zext i8 %.0 to i32
  %i13 = or i32 %i12, %i11
  %i14 = trunc i32 %i13 to i8
  %i15 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 20
  %i16 = load i32, ptr %i15, align 8
  %i17 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 19
  %i18 = load i32, ptr %i17, align 4
  %i19 = icmp slt i32 %i16, %i18
  br i1 %i19, label %bb92, label %bb21

bb21:                                             ; preds = %bb9
  %i22 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 1
  %i23 = load i32, ptr %i22, align 8
  %i24 = icmp eq i32 %i23, 4
  br i1 %i24, label %bb25, label %bb34

bb25:                                             ; preds = %bb21
  %i26 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 3
  %i27 = load i32, ptr %i26, align 8
  %i28 = icmp eq i32 %i27, 0
  br i1 %i28, label %bb29, label %bb34

bb29:                                             ; preds = %bb25
  %i30 = call zeroext i8 @isempty_RL(ptr noundef %i4)
  %i31 = zext i8 %i30 to i32
  %i32 = icmp ne i32 %i31, 0
  br i1 %i32, label %bb92, label %bb34

bb34:                                             ; preds = %bb29, %bb25, %bb21
  call void @prepare_new_block(ptr noundef %i4)
  %i35 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 2
  store i32 2, ptr %i35, align 4
  %i36 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 1
  %i37 = load i32, ptr %i36, align 8
  %i38 = icmp eq i32 %i37, 3
  br i1 %i38, label %bb39, label %bb49

bb39:                                             ; preds = %bb34
  %i40 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 3
  %i41 = load i32, ptr %i40, align 8
  %i42 = icmp eq i32 %i41, 0
  br i1 %i42, label %bb43, label %bb49

bb43:                                             ; preds = %bb39
  %i44 = call zeroext i8 @isempty_RL(ptr noundef %i4)
  %i45 = zext i8 %i44 to i32
  %i46 = icmp ne i32 %i45, 0
  br i1 %i46, label %bb92, label %bb49

bb49:                                             ; preds = %bb34, %bb39, %bb43, %bb5
  %.1 = phi i8 [ %.0, %bb5 ], [ %i14, %bb43 ], [ %i14, %bb39 ], [ %i14, %bb34 ]
  %i50 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 2
  %i51 = load i32, ptr %i50, align 4
  %i52 = icmp eq i32 %i51, 2
  br i1 %i52, label %bb53, label %bb91

bb53:                                             ; preds = %bb49
  %i54 = call zeroext i8 @copy_input_until_stop(ptr noundef %i4)
  %i55 = zext i8 %i54 to i32
  %i56 = zext i8 %.01 to i32
  %i57 = or i32 %i56, %i55
  %i58 = trunc i32 %i57 to i8
  %i59 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 1
  %i60 = load i32, ptr %i59, align 8
  %i61 = icmp ne i32 %i60, 2
  br i1 %i61, label %bb62, label %bb73

bb62:                                             ; preds = %bb53
  %i63 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 3
  %i64 = load i32, ptr %i63, align 8
  %i65 = icmp eq i32 %i64, 0
  br i1 %i65, label %bb66, label %bb73

bb66:                                             ; preds = %bb62
  call void @flush_RL(ptr noundef %i4)
  %i67 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 1
  %i68 = load i32, ptr %i67, align 8
  %i69 = icmp eq i32 %i68, 4
  %i70 = zext i1 %i69 to i32
  %i71 = trunc i32 %i70 to i8
  call void @BZ2_compressBlock(ptr noundef %i4, i8 noundef zeroext %i71)
  %i72 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 2
  store i32 1, ptr %i72, align 4
  br label %bb91

bb73:                                             ; preds = %bb62, %bb53
  %i74 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 17
  %i75 = load i32, ptr %i74, align 4
  %i76 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 18
  %i77 = load i32, ptr %i76, align 8
  %i78 = icmp sge i32 %i75, %i77
  br i1 %i78, label %bb79, label %bb81

bb79:                                             ; preds = %bb73
  call void @BZ2_compressBlock(ptr noundef %i4, i8 noundef zeroext 0)
  %i80 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 2
  store i32 1, ptr %i80, align 4
  br label %bb91

bb81:                                             ; preds = %bb73
  %i82 = getelementptr inbounds %struct.EState, ptr %i4, i32 0, i32 0
  %i83 = load ptr, ptr %i82, align 8
  %i84 = getelementptr inbounds %struct.bz_stream, ptr %i83, i32 0, i32 1
  %i85 = load i32, ptr %i84, align 8
  %i86 = icmp eq i32 %i85, 0
  br i1 %i86, label %bb92, label %bb91

bb91:                                             ; preds = %bb66, %bb81, %bb79, %bb49
  %.12 = phi i8 [ %.01, %bb49 ], [ %i58, %bb79 ], [ %i58, %bb81 ], [ %i58, %bb66 ]
  br label %bb5

bb92:                                             ; preds = %bb81, %bb43, %bb29, %bb9
  %.23 = phi i8 [ %.01, %bb9 ], [ %.01, %bb29 ], [ %.01, %bb43 ], [ %i58, %bb81 ]
  %.2 = phi i8 [ %i14, %bb9 ], [ %i14, %bb29 ], [ %i14, %bb43 ], [ %.1, %bb81 ]
  %i93 = zext i8 %.23 to i32
  %i94 = icmp ne i32 %i93, 0
  %i96 = zext i8 %.2 to i32
  %i97 = icmp ne i32 %i96, 0
  %i99 = select i1 %i94, i1 true, i1 %i97
  %i100 = zext i1 %i99 to i32
  %i101 = trunc i32 %i100 to i8
  ret i8 %i101
}

; BZ2_compressBlock (compress.c:602-667), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }

@.str = private unnamed_addr constant [62 x i8] c"    block %d: crc = 0x%08x, combined CRC = 0x%08x, size = %d\0A\00", align 1
@.str.1 = private unnamed_addr constant [36 x i8] c"    final combined CRC = 0x%08x\0A   \00", align 1
@stderr = external global ptr, align 8

define dso_local void @BZ2_compressBlock(ptr noundef %arg, i8 noundef zeroext %arg1) #0 {
bb:
  %i = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i2 = load i32, ptr %i, align 4
  %i3 = icmp sgt i32 %i2, 0
  br i1 %i3, label %bb4, label %bb43

bb4:                                              ; preds = %bb
  %i5 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 26
  %i6 = load i32, ptr %i5, align 8
  %i7 = xor i32 %i6, -1
  %i8 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 26
  store i32 %i7, ptr %i8, align 8
  %i9 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 27
  %i10 = load i32, ptr %i9, align 4
  %i11 = shl i32 %i10, 1
  %i12 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 27
  %i13 = load i32, ptr %i12, align 4
  %i14 = lshr i32 %i13, 31
  %i15 = or i32 %i11, %i14
  %i16 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 27
  store i32 %i15, ptr %i16, align 4
  %i17 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 26
  %i18 = load i32, ptr %i17, align 8
  %i19 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 27
  %i20 = load i32, ptr %i19, align 4
  %i21 = xor i32 %i20, %i18
  store i32 %i21, ptr %i19, align 4
  %i22 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 29
  %i23 = load i32, ptr %i22, align 4
  %i24 = icmp sgt i32 %i23, 1
  br i1 %i24, label %bb25, label %bb27

bb25:                                             ; preds = %bb4
  %i26 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 19
  store i32 0, ptr %i26, align 4
  br label %bb27

bb27:                                             ; preds = %bb25, %bb4
  %i28 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 28
  %i29 = load i32, ptr %i28, align 8
  %i30 = icmp sge i32 %i29, 2
  br i1 %i30, label %bb31, label %bb42

bb31:                                             ; preds = %bb27
  %i32 = load ptr, ptr @stderr, align 8
  %i33 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 29
  %i34 = load i32, ptr %i33, align 4
  %i35 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 26
  %i36 = load i32, ptr %i35, align 8
  %i37 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 27
  %i38 = load i32, ptr %i37, align 4
  %i39 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i40 = load i32, ptr %i39, align 4
  %i41 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i32, ptr noundef @.str, i32 noundef %i34, i32 noundef %i36, i32 noundef %i38, i32 noundef %i40) #3
  br label %bb42

bb42:                                             ; preds = %bb31, %bb27
  call void @BZ2_blockSort(ptr noundef %arg)
  br label %bb43

bb43:                                             ; preds = %bb42, %bb
  %i44 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 5
  %i45 = load ptr, ptr %i44, align 8
  %i46 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i47 = load i32, ptr %i46, align 4
  %i48 = sext i32 %i47 to i64
  %i49 = getelementptr inbounds i8, ptr %i45, i64 %i48
  %i50 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 11
  store ptr %i49, ptr %i50, align 8
  %i51 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 29
  %i52 = load i32, ptr %i51, align 4
  %i53 = icmp eq i32 %i52, 1
  br i1 %i53, label %bb54, label %bb59

bb54:                                             ; preds = %bb43
  call void @BZ2_bsInitWrite(ptr noundef %arg)
  call void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext 66)
  call void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext 90)
  call void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext 104)
  %i55 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 30
  %i56 = load i32, ptr %i55, align 8
  %i57 = add nsw i32 48, %i56
  %i58 = trunc i32 %i57 to i8
  call void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext %i58)
  br label %bb59

bb59:                                             ; preds = %bb54, %bb43
  %i60 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i61 = load i32, ptr %i60, align 4
  %i62 = icmp sgt i32 %i61, 0
  br i1 %i62, label %bb63, label %bb68

bb63:                                             ; preds = %bb59
  call void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext 49)
  call void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext 65)
  call void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext 89)
  call void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext 38)
  call void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext 83)
  call void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext 89)
  %i64 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 26
  %i65 = load i32, ptr %i64, align 8
  call void @bsPutUInt32(ptr noundef %arg, i32 noundef %i65)
  call void @bsW(ptr noundef %arg, i32 noundef 1, i32 noundef 0)
  %i66 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 7
  %i67 = load i32, ptr %i66, align 8
  call void @bsW(ptr noundef %arg, i32 noundef 24, i32 noundef %i67)
  call void @generateMTFValues(ptr noundef %arg)
  call void @sendMTFValues(ptr noundef %arg)
  br label %bb68

bb68:                                             ; preds = %bb63, %bb59
  %i69 = icmp ne i8 %arg1, 0
  br i1 %i69, label %bb70, label %bb82

bb70:                                             ; preds = %bb68
  call void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext 23)
  call void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext 114)
  call void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext 69)
  call void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext 56)
  call void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext 80)
  call void @bsPutUChar(ptr noundef %arg, i8 noundef zeroext -112)
  %i71 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 27
  %i72 = load i32, ptr %i71, align 4
  call void @bsPutUInt32(ptr noundef %arg, i32 noundef %i72)
  %i73 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 28
  %i74 = load i32, ptr %i73, align 8
  %i75 = icmp sge i32 %i74, 2
  br i1 %i75, label %bb76, label %bb81

bb76:                                             ; preds = %bb70
  %i77 = load ptr, ptr @stderr, align 8
  %i78 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 27
  %i79 = load i32, ptr %i78, align 4
  %i80 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i77, ptr noundef @.str.1, i32 noundef %i79) #3
  br label %bb81

bb81:                                             ; preds = %bb76, %bb70
  call void @bsFinishWrite(ptr noundef %arg)
  br label %bb82

bb82:                                             ; preds = %bb81, %bb68
  ret void
}

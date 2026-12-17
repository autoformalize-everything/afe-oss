; BZ2_blockSort (blocksort.c:1031-1089), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }

@.str = private unnamed_addr constant [38 x i8] c"      %d work, %d block, ratio %5.2f\0A\00", align 1
@.str.1 = private unnamed_addr constant [54 x i8] c"    too repetitive; using fallback sorting algorithm\0A\00", align 1
@stderr = external global ptr, align 8

define dso_local void @BZ2_blockSort(ptr noundef %arg) #0 {
bb:
  %i = alloca i32, align 4
  %i3 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 8
  %i4 = load ptr, ptr %i3, align 8
  %i5 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 9
  %i6 = load ptr, ptr %i5, align 8
  %i7 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 6
  %i8 = load ptr, ptr %i7, align 8
  %i9 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i10 = load i32, ptr %i9, align 4
  %i11 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 28
  %i12 = load i32, ptr %i11, align 8
  %i13 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 12
  %i14 = load i32, ptr %i13, align 8
  %i15 = icmp slt i32 %i10, 10000
  br i1 %i15, label %bb16, label %bb21

bb16:                                             ; preds = %bb
  %i17 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 4
  %i18 = load ptr, ptr %i17, align 8
  %i19 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 5
  %i20 = load ptr, ptr %i19, align 8
  call void @fallbackSort(ptr noundef %i18, ptr noundef %i20, ptr noundef %i8, i32 noundef %i10, i32 noundef %i12)
  br label %bb70

bb21:                                             ; preds = %bb
  %i22 = add nsw i32 %i10, 34
  %i23 = and i32 %i22, 1
  %i24 = icmp ne i32 %i23, 0
  %i26 = add nsw i32 %i22, 1
  %spec.select = select i1 %i24, i32 %i26, i32 %i22
  %i28 = sext i32 %spec.select to i64
  %i29 = getelementptr inbounds i8, ptr %i6, i64 %i28
  %i30 = icmp slt i32 %i14, 1
  %.01 = select i1 %i30, i32 1, i32 %i14
  %i33 = icmp sgt i32 %.01, 100
  %.12 = select i1 %i33, i32 100, i32 %.01
  %i36 = sub nsw i32 %.12, 1
  %i37 = sdiv i32 %i36, 3
  %i38 = mul nsw i32 %i10, %i37
  store i32 %i38, ptr %i, align 4
  call void @mainSort(ptr noundef %i4, ptr noundef %i6, ptr noundef %i29, ptr noundef %i8, i32 noundef %i10, i32 noundef %i12, ptr noundef %i)
  %i39 = icmp sge i32 %i12, 3
  br i1 %i39, label %bb40, label %bb56

bb40:                                             ; preds = %bb21
  %i41 = load ptr, ptr @stderr, align 8
  %i42 = load i32, ptr %i, align 4
  %i43 = sub nsw i32 %i38, %i42
  %i44 = load i32, ptr %i, align 4
  %i45 = sub nsw i32 %i38, %i44
  %i46 = sitofp i32 %i45 to float
  %i47 = icmp eq i32 %i10, 0
  %.i10 = select i1 %i47, i32 1, i32 %i10
  %i52 = sitofp i32 %.i10 to float
  %i53 = fdiv float %i46, %i52
  %i54 = fpext float %i53 to double
  %i55 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i41, ptr noundef @.str, i32 noundef %i43, i32 noundef %i10, double noundef %i54) #3
  br label %bb56

bb56:                                             ; preds = %bb40, %bb21
  %i57 = load i32, ptr %i, align 4
  %i58 = icmp slt i32 %i57, 0
  br i1 %i58, label %bb59, label %bb70

bb59:                                             ; preds = %bb56
  %i60 = icmp sge i32 %i12, 2
  br i1 %i60, label %bb61, label %bb64

bb61:                                             ; preds = %bb59
  %i62 = load ptr, ptr @stderr, align 8
  %i63 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i62, ptr noundef @.str.1) #3
  br label %bb64

bb64:                                             ; preds = %bb61, %bb59
  %i65 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 4
  %i66 = load ptr, ptr %i65, align 8
  %i67 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 5
  %i68 = load ptr, ptr %i67, align 8
  call void @fallbackSort(ptr noundef %i66, ptr noundef %i68, ptr noundef %i8, i32 noundef %i10, i32 noundef %i12)
  br label %bb70

bb70:                                             ; preds = %bb56, %bb64, %bb16
  %i71 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 7
  store i32 -1, ptr %i71, align 8
  br label %bb72

bb72:                                             ; preds = %bb84, %bb70
  %.1 = phi i32 [ 0, %bb70 ], [ %i85, %bb84 ]
  %i73 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i74 = load i32, ptr %i73, align 4
  %i75 = icmp slt i32 %.1, %i74
  br i1 %i75, label %bb76, label %bb86

bb76:                                             ; preds = %bb72
  %i77 = sext i32 %.1 to i64
  %i78 = getelementptr inbounds i32, ptr %i4, i64 %i77
  %i79 = load i32, ptr %i78, align 4
  %i80 = icmp eq i32 %i79, 0
  br i1 %i80, label %bb81, label %bb84

bb81:                                             ; preds = %bb76
  %i82 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 7
  store i32 %.1, ptr %i82, align 8
  br label %bb86

bb84:                                             ; preds = %bb76
  %i85 = add nsw i32 %.1, 1
  br label %bb72, !llvm.loop !6

bb86:                                             ; preds = %bb81, %bb72
  %i87 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 7
  %i88 = load i32, ptr %i87, align 8
  %i89 = icmp ne i32 %i88, -1
  br i1 %i89, label %bb91, label %bb90

bb90:                                             ; preds = %bb86
  call void @BZ2_bz__AssertH__fail(i32 noundef 1003)
  br label %bb91

bb91:                                             ; preds = %bb90, %bb86
  ret void
}

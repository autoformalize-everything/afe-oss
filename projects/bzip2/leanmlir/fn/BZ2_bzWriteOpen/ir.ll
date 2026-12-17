; BZ2_bzWriteOpen (bzlib.c:916-959), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.bzFile = type { ptr, [5000 x i8], i32, i8, %struct.bz_stream, i32, i8 }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }


define dso_local ptr @BZ2_bzWriteOpen(ptr noundef %arg, ptr noundef %arg2, i32 noundef %arg3, i32 noundef %arg4, i32 noundef %arg5) #0 {
bb:
  %i = icmp ne ptr %arg, null
  br i1 %i, label %bb6, label %bb7

bb6:                                              ; preds = %bb
  store i32 0, ptr %arg, align 4
  br label %bb7

bb7:                                              ; preds = %bb6, %bb
  %i8 = icmp ne ptr null, null
  br i1 %i8, label %bb9, label %bb11

bb9:                                              ; preds = %bb7
  %i10 = getelementptr inbounds %struct.bzFile, ptr null, i32 0, i32 5
  store i32 0, ptr %i10, align 8
  br label %bb11

bb11:                                             ; preds = %bb9, %bb7
  %i12 = icmp eq ptr %arg2, null
  %i14 = icmp slt i32 %arg3, 1
  %or.cond = or i1 %i12, %i14
  %i16 = icmp sgt i32 %arg3, 9
  %or.cond92 = or i1 %or.cond, %i16
  %i18 = icmp slt i32 %arg5, 0
  %or.cond93 = or i1 %or.cond92, %i18
  %i20 = icmp sgt i32 %arg5, 250
  %or.cond94 = or i1 %or.cond93, %i20
  %i22 = icmp slt i32 %arg4, 0
  %or.cond95 = or i1 %or.cond94, %i22
  %i24 = icmp sgt i32 %arg4, 4
  %or.cond96 = or i1 %or.cond95, %i24
  br i1 %or.cond96, label %bb25, label %bb33

bb25:                                             ; preds = %bb11
  %i26 = icmp ne ptr %arg, null
  br i1 %i26, label %bb27, label %bb28

bb27:                                             ; preds = %bb25
  store i32 -2, ptr %arg, align 4
  br label %bb28

bb28:                                             ; preds = %bb27, %bb25
  %i29 = icmp ne ptr null, null
  br i1 %i29, label %bb30, label %bb91

bb30:                                             ; preds = %bb28
  %i31 = getelementptr inbounds %struct.bzFile, ptr null, i32 0, i32 5
  store i32 -2, ptr %i31, align 8
  br label %bb91

bb33:                                             ; preds = %bb11
  %i34 = call i32 @ferror(ptr noundef %arg2) #8
  %i35 = icmp ne i32 %i34, 0
  br i1 %i35, label %bb36, label %bb44

bb36:                                             ; preds = %bb33
  %i37 = icmp ne ptr %arg, null
  br i1 %i37, label %bb38, label %bb39

bb38:                                             ; preds = %bb36
  store i32 -6, ptr %arg, align 4
  br label %bb39

bb39:                                             ; preds = %bb38, %bb36
  %i40 = icmp ne ptr null, null
  br i1 %i40, label %bb41, label %bb91

bb41:                                             ; preds = %bb39
  %i42 = getelementptr inbounds %struct.bzFile, ptr null, i32 0, i32 5
  store i32 -6, ptr %i42, align 8
  br label %bb91

bb44:                                             ; preds = %bb33
  %i45 = call noalias ptr @malloc(i64 noundef 5104) #10
  %i46 = icmp eq ptr %i45, null
  br i1 %i46, label %bb47, label %bb55

bb47:                                             ; preds = %bb44
  %i48 = icmp ne ptr %arg, null
  br i1 %i48, label %bb49, label %bb50

bb49:                                             ; preds = %bb47
  store i32 -3, ptr %arg, align 4
  br label %bb50

bb50:                                             ; preds = %bb49, %bb47
  %i51 = icmp ne ptr %i45, null
  br i1 %i51, label %bb52, label %bb91

bb52:                                             ; preds = %bb50
  %i53 = getelementptr inbounds %struct.bzFile, ptr %i45, i32 0, i32 5
  store i32 -3, ptr %i53, align 8
  br label %bb91

bb55:                                             ; preds = %bb44
  %i56 = icmp ne ptr %arg, null
  br i1 %i56, label %bb57, label %bb58

bb57:                                             ; preds = %bb55
  store i32 0, ptr %arg, align 4
  br label %bb58

bb58:                                             ; preds = %bb57, %bb55
  %i59 = icmp ne ptr %i45, null
  br i1 %i59, label %bb60, label %bb62

bb60:                                             ; preds = %bb58
  %i61 = getelementptr inbounds %struct.bzFile, ptr %i45, i32 0, i32 5
  store i32 0, ptr %i61, align 8
  br label %bb62

bb62:                                             ; preds = %bb60, %bb58
  %i63 = getelementptr inbounds %struct.bzFile, ptr %i45, i32 0, i32 6
  store i8 0, ptr %i63, align 4
  %i64 = getelementptr inbounds %struct.bzFile, ptr %i45, i32 0, i32 2
  store i32 0, ptr %i64, align 8
  %i65 = getelementptr inbounds %struct.bzFile, ptr %i45, i32 0, i32 0
  store ptr %arg2, ptr %i65, align 8
  %i66 = getelementptr inbounds %struct.bzFile, ptr %i45, i32 0, i32 3
  store i8 1, ptr %i66, align 4
  %i67 = getelementptr inbounds %struct.bzFile, ptr %i45, i32 0, i32 4
  %i68 = getelementptr inbounds %struct.bz_stream, ptr %i67, i32 0, i32 9
  store ptr null, ptr %i68, align 8
  %i69 = getelementptr inbounds %struct.bzFile, ptr %i45, i32 0, i32 4
  %i70 = getelementptr inbounds %struct.bz_stream, ptr %i69, i32 0, i32 10
  store ptr null, ptr %i70, align 8
  %i71 = getelementptr inbounds %struct.bzFile, ptr %i45, i32 0, i32 4
  %i72 = getelementptr inbounds %struct.bz_stream, ptr %i71, i32 0, i32 11
  store ptr null, ptr %i72, align 8
  %i73 = icmp eq i32 %arg5, 0
  %spec.select = select i1 %i73, i32 30, i32 %arg5
  %i76 = getelementptr inbounds %struct.bzFile, ptr %i45, i32 0, i32 4
  %i77 = call i32 @BZ2_bzCompressInit(ptr noundef %i76, i32 noundef %arg3, i32 noundef %arg4, i32 noundef %spec.select)
  %i78 = icmp ne i32 %i77, 0
  br i1 %i78, label %bb79, label %bb87

bb79:                                             ; preds = %bb62
  %i80 = icmp ne ptr %arg, null
  br i1 %i80, label %bb81, label %bb82

bb81:                                             ; preds = %bb79
  store i32 %i77, ptr %arg, align 4
  br label %bb82

bb82:                                             ; preds = %bb81, %bb79
  %i83 = icmp ne ptr %i45, null
  br i1 %i83, label %bb84, label %bb86

bb84:                                             ; preds = %bb82
  %i85 = getelementptr inbounds %struct.bzFile, ptr %i45, i32 0, i32 5
  store i32 %i77, ptr %i85, align 8
  br label %bb86

bb86:                                             ; preds = %bb84, %bb82
  call void @free(ptr noundef %i45) #8
  br label %bb91

bb87:                                             ; preds = %bb62
  %i88 = getelementptr inbounds %struct.bzFile, ptr %i45, i32 0, i32 4
  %i89 = getelementptr inbounds %struct.bz_stream, ptr %i88, i32 0, i32 1
  store i32 0, ptr %i89, align 8
  %i90 = getelementptr inbounds %struct.bzFile, ptr %i45, i32 0, i32 6
  store i8 1, ptr %i90, align 4
  br label %bb91

bb91:                                             ; preds = %bb50, %bb52, %bb39, %bb41, %bb28, %bb30, %bb87, %bb86
  %.0 = phi ptr [ null, %bb86 ], [ %i45, %bb87 ], [ null, %bb30 ], [ null, %bb28 ], [ null, %bb41 ], [ null, %bb39 ], [ null, %bb52 ], [ null, %bb50 ]
  ret ptr %.0
}

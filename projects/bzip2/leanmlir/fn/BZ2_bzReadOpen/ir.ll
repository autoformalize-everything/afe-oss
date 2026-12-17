; BZ2_bzReadOpen (bzlib.c:1090-1142), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.bzFile = type { ptr, [5000 x i8], i32, i8, %struct.bz_stream, i32, i8 }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }


define dso_local ptr @BZ2_bzReadOpen(ptr noundef %arg, ptr noundef %arg3, i32 noundef %arg4, i32 noundef %arg5, ptr noundef %arg6, i32 noundef %arg7) #0 {
bb:
  %i = icmp ne ptr %arg, null
  br i1 %i, label %bb8, label %bb9

bb8:                                              ; preds = %bb
  store i32 0, ptr %arg, align 4
  br label %bb9

bb9:                                              ; preds = %bb8, %bb
  %i10 = icmp ne ptr null, null
  br i1 %i10, label %bb11, label %bb13

bb11:                                             ; preds = %bb9
  %i12 = getelementptr inbounds %struct.bzFile, ptr null, i32 0, i32 5
  store i32 0, ptr %i12, align 8
  br label %bb13

bb13:                                             ; preds = %bb11, %bb9
  %i14 = icmp eq ptr %arg3, null
  br i1 %i14, label %bb33, label %bb15

bb15:                                             ; preds = %bb13
  switch i32 %arg5, label %bb33 [
    i32 0, label %bb19
    i32 1, label %bb19
  ]

bb19:                                             ; preds = %bb15, %bb15
  %i20 = icmp slt i32 %arg4, 0
  %i22 = icmp sgt i32 %arg4, 4
  %or.cond = or i1 %i20, %i22
  br i1 %or.cond, label %bb33, label %bb23

bb23:                                             ; preds = %bb19
  %i24 = icmp eq ptr %arg6, null
  %i26 = icmp ne i32 %arg7, 0
  %or.cond118 = and i1 %i24, %i26
  br i1 %or.cond118, label %bb33, label %bb27

bb27:                                             ; preds = %bb23
  %i28 = icmp ne ptr %arg6, null
  br i1 %i28, label %bb29, label %bb41

bb29:                                             ; preds = %bb27
  %i30 = icmp slt i32 %arg7, 0
  %i32 = icmp sgt i32 %arg7, 5000
  %or.cond119 = or i1 %i30, %i32
  br i1 %or.cond119, label %bb33, label %bb41

bb33:                                             ; preds = %bb23, %bb15, %bb29, %bb19, %bb13
  %i34 = icmp ne ptr %arg, null
  br i1 %i34, label %bb35, label %bb36

bb35:                                             ; preds = %bb33
  store i32 -2, ptr %arg, align 4
  br label %bb36

bb36:                                             ; preds = %bb35, %bb33
  %i37 = icmp ne ptr null, null
  br i1 %i37, label %bb38, label %bb117

bb38:                                             ; preds = %bb36
  %i39 = getelementptr inbounds %struct.bzFile, ptr null, i32 0, i32 5
  store i32 -2, ptr %i39, align 8
  br label %bb117

bb41:                                             ; preds = %bb29, %bb27
  %i42 = call i32 @ferror(ptr noundef %arg3) #8
  %i43 = icmp ne i32 %i42, 0
  br i1 %i43, label %bb44, label %bb52

bb44:                                             ; preds = %bb41
  %i45 = icmp ne ptr %arg, null
  br i1 %i45, label %bb46, label %bb47

bb46:                                             ; preds = %bb44
  store i32 -6, ptr %arg, align 4
  br label %bb47

bb47:                                             ; preds = %bb46, %bb44
  %i48 = icmp ne ptr null, null
  br i1 %i48, label %bb49, label %bb117

bb49:                                             ; preds = %bb47
  %i50 = getelementptr inbounds %struct.bzFile, ptr null, i32 0, i32 5
  store i32 -6, ptr %i50, align 8
  br label %bb117

bb52:                                             ; preds = %bb41
  %i53 = call noalias ptr @malloc(i64 noundef 5104) #10
  %i54 = icmp eq ptr %i53, null
  br i1 %i54, label %bb55, label %bb63

bb55:                                             ; preds = %bb52
  %i56 = icmp ne ptr %arg, null
  br i1 %i56, label %bb57, label %bb58

bb57:                                             ; preds = %bb55
  store i32 -3, ptr %arg, align 4
  br label %bb58

bb58:                                             ; preds = %bb57, %bb55
  %i59 = icmp ne ptr %i53, null
  br i1 %i59, label %bb60, label %bb117

bb60:                                             ; preds = %bb58
  %i61 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 5
  store i32 -3, ptr %i61, align 8
  br label %bb117

bb63:                                             ; preds = %bb52
  %i64 = icmp ne ptr %arg, null
  br i1 %i64, label %bb65, label %bb66

bb65:                                             ; preds = %bb63
  store i32 0, ptr %arg, align 4
  br label %bb66

bb66:                                             ; preds = %bb65, %bb63
  %i67 = icmp ne ptr %i53, null
  br i1 %i67, label %bb68, label %bb70

bb68:                                             ; preds = %bb66
  %i69 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 5
  store i32 0, ptr %i69, align 8
  br label %bb70

bb70:                                             ; preds = %bb68, %bb66
  %i71 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 6
  store i8 0, ptr %i71, align 4
  %i72 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 0
  store ptr %arg3, ptr %i72, align 8
  %i73 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 2
  store i32 0, ptr %i73, align 8
  %i74 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 3
  store i8 0, ptr %i74, align 4
  %i75 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 4
  %i76 = getelementptr inbounds %struct.bz_stream, ptr %i75, i32 0, i32 9
  store ptr null, ptr %i76, align 8
  %i77 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 4
  %i78 = getelementptr inbounds %struct.bz_stream, ptr %i77, i32 0, i32 10
  store ptr null, ptr %i78, align 8
  %i79 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 4
  %i80 = getelementptr inbounds %struct.bz_stream, ptr %i79, i32 0, i32 11
  store ptr null, ptr %i80, align 8
  br label %bb81

bb81:                                             ; preds = %bb83, %bb70
  %.02 = phi ptr [ %arg6, %bb70 ], [ %i93, %bb83 ]
  %.01 = phi i32 [ %arg7, %bb70 ], [ %i94, %bb83 ]
  %i82 = icmp sgt i32 %.01, 0
  br i1 %i82, label %bb83, label %bb95

bb83:                                             ; preds = %bb81
  %i84 = load i8, ptr %.02, align 1
  %i85 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 1
  %i86 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 2
  %i87 = load i32, ptr %i86, align 8
  %i88 = sext i32 %i87 to i64
  %i89 = getelementptr inbounds [5000 x i8], ptr %i85, i64 0, i64 %i88
  store i8 %i84, ptr %i89, align 1
  %i90 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 2
  %i91 = load i32, ptr %i90, align 8
  %i92 = add nsw i32 %i91, 1
  store i32 %i92, ptr %i90, align 8
  %i93 = getelementptr inbounds i8, ptr %.02, i64 1
  %i94 = add nsw i32 %.01, -1
  br label %bb81, !llvm.loop !9

bb95:                                             ; preds = %bb81
  %i96 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 4
  %i97 = call i32 @BZ2_bzDecompressInit(ptr noundef %i96, i32 noundef %arg4, i32 noundef %arg5)
  %i98 = icmp ne i32 %i97, 0
  br i1 %i98, label %bb99, label %bb107

bb99:                                             ; preds = %bb95
  %i100 = icmp ne ptr %arg, null
  br i1 %i100, label %bb101, label %bb102

bb101:                                            ; preds = %bb99
  store i32 %i97, ptr %arg, align 4
  br label %bb102

bb102:                                            ; preds = %bb101, %bb99
  %i103 = icmp ne ptr %i53, null
  br i1 %i103, label %bb104, label %bb106

bb104:                                            ; preds = %bb102
  %i105 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 5
  store i32 %i97, ptr %i105, align 8
  br label %bb106

bb106:                                            ; preds = %bb104, %bb102
  call void @free(ptr noundef %i53) #8
  br label %bb117

bb107:                                            ; preds = %bb95
  %i108 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 2
  %i109 = load i32, ptr %i108, align 8
  %i110 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 4
  %i111 = getelementptr inbounds %struct.bz_stream, ptr %i110, i32 0, i32 1
  store i32 %i109, ptr %i111, align 8
  %i112 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 1
  %i113 = getelementptr inbounds [5000 x i8], ptr %i112, i64 0, i64 0
  %i114 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 4
  %i115 = getelementptr inbounds %struct.bz_stream, ptr %i114, i32 0, i32 0
  store ptr %i113, ptr %i115, align 8
  %i116 = getelementptr inbounds %struct.bzFile, ptr %i53, i32 0, i32 6
  store i8 1, ptr %i116, align 4
  br label %bb117

bb117:                                            ; preds = %bb58, %bb60, %bb47, %bb49, %bb36, %bb38, %bb107, %bb106
  %.0 = phi ptr [ null, %bb106 ], [ %i53, %bb107 ], [ null, %bb38 ], [ null, %bb36 ], [ null, %bb49 ], [ null, %bb47 ], [ null, %bb60 ], [ null, %bb58 ]
  ret ptr %.0
}

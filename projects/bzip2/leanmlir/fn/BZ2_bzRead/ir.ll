; BZ2_bzRead (bzlib.c:1164-1220), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.bzFile = type { ptr, [5000 x i8], i32, i8, %struct.bz_stream, i32, i8 }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }


define dso_local i32 @BZ2_bzRead(ptr noundef %arg, ptr noundef %arg1, ptr noundef %arg2, i32 noundef %arg3) #0 {
bb:
  %i = icmp ne ptr %arg, null
  br i1 %i, label %bb4, label %bb5

bb4:                                              ; preds = %bb
  store i32 0, ptr %arg, align 4
  br label %bb5

bb5:                                              ; preds = %bb4, %bb
  %magicptr = ptrtoint ptr %arg1 to i64
  %cond = icmp eq i64 %magicptr, 0
  br i1 %cond, label %bb15, label %bb7

bb7:                                              ; preds = %bb5
  %i8 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 0, ptr %i8, align 8
  %i10 = icmp eq ptr %arg1, null
  %i12 = icmp eq ptr %arg2, null
  %or.cond = or i1 %i10, %i12
  %i14 = icmp slt i32 %arg3, 0
  %or.cond171 = or i1 %or.cond, %i14
  br i1 %or.cond171, label %bb15, label %bb23

bb15:                                             ; preds = %bb5, %bb7
  %i16 = icmp ne ptr %arg, null
  br i1 %i16, label %bb17, label %bb18

bb17:                                             ; preds = %bb15
  store i32 -2, ptr %arg, align 4
  br label %bb18

bb18:                                             ; preds = %bb17, %bb15
  %i19 = icmp ne ptr %arg1, null
  br i1 %i19, label %bb20, label %bb170

bb20:                                             ; preds = %bb18
  %i21 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -2, ptr %i21, align 8
  br label %bb170

bb23:                                             ; preds = %bb7
  %i24 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 3
  %i25 = load i8, ptr %i24, align 4
  %i26 = icmp ne i8 %i25, 0
  br i1 %i26, label %bb27, label %bb35

bb27:                                             ; preds = %bb23
  %i28 = icmp ne ptr %arg, null
  br i1 %i28, label %bb29, label %bb30

bb29:                                             ; preds = %bb27
  store i32 -1, ptr %arg, align 4
  br label %bb30

bb30:                                             ; preds = %bb29, %bb27
  %i31 = icmp ne ptr %arg1, null
  br i1 %i31, label %bb32, label %bb170

bb32:                                             ; preds = %bb30
  %i33 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -1, ptr %i33, align 8
  br label %bb170

bb35:                                             ; preds = %bb23
  %i36 = icmp eq i32 %arg3, 0
  br i1 %i36, label %bb37, label %bb45

bb37:                                             ; preds = %bb35
  %i38 = icmp ne ptr %arg, null
  br i1 %i38, label %bb39, label %bb40

bb39:                                             ; preds = %bb37
  store i32 0, ptr %arg, align 4
  br label %bb40

bb40:                                             ; preds = %bb39, %bb37
  %i41 = icmp ne ptr %arg1, null
  br i1 %i41, label %bb42, label %bb170

bb42:                                             ; preds = %bb40
  %i43 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 0, ptr %i43, align 8
  br label %bb170

bb45:                                             ; preds = %bb35
  %i46 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i47 = getelementptr inbounds %struct.bz_stream, ptr %i46, i32 0, i32 5
  store i32 %arg3, ptr %i47, align 8
  %i48 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i49 = getelementptr inbounds %struct.bz_stream, ptr %i48, i32 0, i32 4
  store ptr %arg2, ptr %i49, align 8
  br label %bb50

bb50:                                             ; preds = %bb156, %bb45
  %i51 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 0
  %i52 = load ptr, ptr %i51, align 8
  %i53 = call i32 @ferror(ptr noundef %i52) #8
  %i54 = icmp ne i32 %i53, 0
  br i1 %i54, label %bb55, label %bb63

bb55:                                             ; preds = %bb50
  %i56 = icmp ne ptr %arg, null
  br i1 %i56, label %bb57, label %bb58

bb57:                                             ; preds = %bb55
  store i32 -6, ptr %arg, align 4
  br label %bb58

bb58:                                             ; preds = %bb57, %bb55
  %i59 = icmp ne ptr %arg1, null
  br i1 %i59, label %bb60, label %bb170

bb60:                                             ; preds = %bb58
  %i61 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -6, ptr %i61, align 8
  br label %bb170

bb63:                                             ; preds = %bb50
  %i64 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i65 = getelementptr inbounds %struct.bz_stream, ptr %i64, i32 0, i32 1
  %i66 = load i32, ptr %i65, align 8
  %i67 = icmp eq i32 %i66, 0
  br i1 %i67, label %bb68, label %bb102

bb68:                                             ; preds = %bb63
  %i69 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 0
  %i70 = load ptr, ptr %i69, align 8
  %i71 = call zeroext i8 @myfeof(ptr noundef %i70)
  %i72 = icmp ne i8 %i71, 0
  br i1 %i72, label %bb102, label %bb73

bb73:                                             ; preds = %bb68
  %i74 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 1
  %i75 = getelementptr inbounds [5000 x i8], ptr %i74, i64 0, i64 0
  %i76 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 0
  %i77 = load ptr, ptr %i76, align 8
  %i78 = call i64 @fread(ptr noundef %i75, i64 noundef 1, i64 noundef 5000, ptr noundef %i77)
  %i79 = trunc i64 %i78 to i32
  %i80 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 0
  %i81 = load ptr, ptr %i80, align 8
  %i82 = call i32 @ferror(ptr noundef %i81) #8
  %i83 = icmp ne i32 %i82, 0
  br i1 %i83, label %bb84, label %bb92

bb84:                                             ; preds = %bb73
  %i85 = icmp ne ptr %arg, null
  br i1 %i85, label %bb86, label %bb87

bb86:                                             ; preds = %bb84
  store i32 -6, ptr %arg, align 4
  br label %bb87

bb87:                                             ; preds = %bb86, %bb84
  %i88 = icmp ne ptr %arg1, null
  br i1 %i88, label %bb89, label %bb170

bb89:                                             ; preds = %bb87
  %i90 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -6, ptr %i90, align 8
  br label %bb170

bb92:                                             ; preds = %bb73
  %i93 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 2
  store i32 %i79, ptr %i93, align 8
  %i94 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 2
  %i95 = load i32, ptr %i94, align 8
  %i96 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i97 = getelementptr inbounds %struct.bz_stream, ptr %i96, i32 0, i32 1
  store i32 %i95, ptr %i97, align 8
  %i98 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 1
  %i99 = getelementptr inbounds [5000 x i8], ptr %i98, i64 0, i64 0
  %i100 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i101 = getelementptr inbounds %struct.bz_stream, ptr %i100, i32 0, i32 0
  store ptr %i99, ptr %i101, align 8
  br label %bb102

bb102:                                            ; preds = %bb92, %bb68, %bb63
  %i103 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i104 = call i32 @BZ2_bzDecompress(ptr noundef %i103)
  switch i32 %i104, label %bb108 [
    i32 0, label %bb118
    i32 4, label %bb144
  ]

bb108:                                            ; preds = %bb102
  %i109 = icmp ne ptr %arg, null
  br i1 %i109, label %bb110, label %bb111

bb110:                                            ; preds = %bb108
  store i32 %i104, ptr %arg, align 4
  br label %bb111

bb111:                                            ; preds = %bb110, %bb108
  %i112 = icmp ne ptr %arg1, null
  br i1 %i112, label %bb113, label %bb170

bb113:                                            ; preds = %bb111
  %i114 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 %i104, ptr %i114, align 8
  br label %bb170

bb118:                                            ; preds = %bb102
  %i119 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 0
  %i120 = load ptr, ptr %i119, align 8
  %i121 = call zeroext i8 @myfeof(ptr noundef %i120)
  %i122 = zext i8 %i121 to i32
  %i123 = icmp ne i32 %i122, 0
  br i1 %i123, label %bb124, label %bb142

bb124:                                            ; preds = %bb118
  %i125 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i126 = getelementptr inbounds %struct.bz_stream, ptr %i125, i32 0, i32 1
  %i127 = load i32, ptr %i126, align 8
  %i128 = icmp eq i32 %i127, 0
  br i1 %i128, label %bb129, label %bb142

bb129:                                            ; preds = %bb124
  %i130 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i131 = getelementptr inbounds %struct.bz_stream, ptr %i130, i32 0, i32 5
  %i132 = load i32, ptr %i131, align 8
  %i133 = icmp ugt i32 %i132, 0
  br i1 %i133, label %bb134, label %bb142

bb134:                                            ; preds = %bb129
  %i135 = icmp ne ptr %arg, null
  br i1 %i135, label %bb136, label %bb137

bb136:                                            ; preds = %bb134
  store i32 -7, ptr %arg, align 4
  br label %bb137

bb137:                                            ; preds = %bb136, %bb134
  %i138 = icmp ne ptr %arg1, null
  br i1 %i138, label %bb139, label %bb170

bb139:                                            ; preds = %bb137
  %i140 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -7, ptr %i140, align 8
  br label %bb170

bb142:                                            ; preds = %bb129, %bb124, %bb118
  %i143 = icmp eq i32 %i104, 4
  br i1 %i143, label %bb144, label %bb156

bb144:                                            ; preds = %bb102, %bb142
  %i145 = icmp ne ptr %arg, null
  br i1 %i145, label %bb146, label %bb147

bb146:                                            ; preds = %bb144
  store i32 4, ptr %arg, align 4
  br label %bb147

bb147:                                            ; preds = %bb146, %bb144
  %i148 = icmp ne ptr %arg1, null
  br i1 %i148, label %bb149, label %bb151

bb149:                                            ; preds = %bb147
  %i150 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 4, ptr %i150, align 8
  br label %bb151

bb151:                                            ; preds = %bb149, %bb147
  %i152 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i153 = getelementptr inbounds %struct.bz_stream, ptr %i152, i32 0, i32 5
  %i154 = load i32, ptr %i153, align 8
  %i155 = sub i32 %arg3, %i154
  br label %bb170

bb156:                                            ; preds = %bb142
  %i157 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i158 = getelementptr inbounds %struct.bz_stream, ptr %i157, i32 0, i32 5
  %i159 = load i32, ptr %i158, align 8
  %i160 = icmp eq i32 %i159, 0
  br i1 %i160, label %bb161, label %bb50

bb161:                                            ; preds = %bb156
  %i162 = icmp ne ptr %arg, null
  br i1 %i162, label %bb163, label %bb164

bb163:                                            ; preds = %bb161
  store i32 0, ptr %arg, align 4
  br label %bb164

bb164:                                            ; preds = %bb163, %bb161
  %i165 = icmp ne ptr %arg1, null
  br i1 %i165, label %bb166, label %bb170

bb166:                                            ; preds = %bb164
  %i167 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 0, ptr %i167, align 8
  br label %bb170

bb170:                                            ; preds = %bb164, %bb166, %bb137, %bb139, %bb111, %bb113, %bb87, %bb89, %bb58, %bb60, %bb40, %bb42, %bb30, %bb32, %bb18, %bb20, %bb151
  %.0 = phi i32 [ %i155, %bb151 ], [ 0, %bb20 ], [ 0, %bb18 ], [ 0, %bb32 ], [ 0, %bb30 ], [ 0, %bb42 ], [ 0, %bb40 ], [ 0, %bb60 ], [ 0, %bb58 ], [ 0, %bb89 ], [ 0, %bb87 ], [ 0, %bb113 ], [ 0, %bb111 ], [ 0, %bb139 ], [ 0, %bb137 ], [ %arg3, %bb166 ], [ %arg3, %bb164 ]
  ret i32 %.0
}

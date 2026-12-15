; BZ2_bzWriteClose64 (bzlib.c:1021-1086), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.bzFile = type { ptr, [5000 x i8], i32, i8, %struct.bz_stream, i32, i8 }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }


define dso_local void @BZ2_bzWriteClose64(ptr noundef %arg, ptr noundef %arg1, i32 noundef %arg2, ptr noundef %arg3, ptr noundef %arg4, ptr noundef %arg5, ptr noundef %arg6) #0 {
bb:
  %i = icmp eq ptr %arg1, null
  br i1 %i, label %bb7, label %bb15

bb7:                                              ; preds = %bb
  %i8 = icmp ne ptr %arg, null
  br i1 %i8, label %bb9, label %bb10

bb9:                                              ; preds = %bb7
  store i32 0, ptr %arg, align 4
  br label %bb10

bb10:                                             ; preds = %bb9, %bb7
  %i11 = icmp ne ptr %arg1, null
  br i1 %i11, label %bb12, label %bb176

bb12:                                             ; preds = %bb10
  %i13 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 0, ptr %i13, align 8
  br label %bb176

bb15:                                             ; preds = %bb
  %i16 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 3
  %i17 = load i8, ptr %i16, align 4
  %i18 = icmp ne i8 %i17, 0
  br i1 %i18, label %bb27, label %bb19

bb19:                                             ; preds = %bb15
  %i20 = icmp ne ptr %arg, null
  br i1 %i20, label %bb21, label %bb22

bb21:                                             ; preds = %bb19
  store i32 -1, ptr %arg, align 4
  br label %bb22

bb22:                                             ; preds = %bb21, %bb19
  %i23 = icmp ne ptr %arg1, null
  br i1 %i23, label %bb24, label %bb176

bb24:                                             ; preds = %bb22
  %i25 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -1, ptr %i25, align 8
  br label %bb176

bb27:                                             ; preds = %bb15
  %i28 = icmp ne i32 %arg2, 0
  br i1 %i28, label %bb42, label %bb29

bb29:                                             ; preds = %bb27
  %i30 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 0
  %i31 = load ptr, ptr %i30, align 8
  %i32 = call i32 @ferror(ptr noundef %i31) #8
  %i33 = icmp ne i32 %i32, 0
  br i1 %i33, label %bb34, label %bb42

bb34:                                             ; preds = %bb29
  %i35 = icmp ne ptr %arg, null
  br i1 %i35, label %bb36, label %bb37

bb36:                                             ; preds = %bb34
  store i32 -6, ptr %arg, align 4
  br label %bb37

bb37:                                             ; preds = %bb36, %bb34
  %i38 = icmp ne ptr %arg1, null
  br i1 %i38, label %bb39, label %bb176

bb39:                                             ; preds = %bb37
  %i40 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -6, ptr %i40, align 8
  br label %bb176

bb42:                                             ; preds = %bb29, %bb27
  %i43 = icmp ne ptr %arg3, null
  br i1 %i43, label %bb44, label %bb45

bb44:                                             ; preds = %bb42
  store i32 0, ptr %arg3, align 4
  br label %bb45

bb45:                                             ; preds = %bb44, %bb42
  %i46 = icmp ne ptr %arg4, null
  br i1 %i46, label %bb47, label %bb48

bb47:                                             ; preds = %bb45
  store i32 0, ptr %arg4, align 4
  br label %bb48

bb48:                                             ; preds = %bb47, %bb45
  %i49 = icmp ne ptr %arg5, null
  br i1 %i49, label %bb50, label %bb51

bb50:                                             ; preds = %bb48
  store i32 0, ptr %arg5, align 4
  br label %bb51

bb51:                                             ; preds = %bb50, %bb48
  %i52 = icmp ne ptr %arg6, null
  br i1 %i52, label %bb53, label %bb54

bb53:                                             ; preds = %bb51
  store i32 0, ptr %arg6, align 4
  br label %bb54

bb54:                                             ; preds = %bb53, %bb51
  %cond = icmp eq i32 %arg2, 0
  br i1 %cond, label %bb56, label %bb142

bb56:                                             ; preds = %bb54
  %i57 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  %i58 = load i32, ptr %i57, align 8
  %i59 = icmp eq i32 %i58, 0
  br i1 %i59, label %bb61, label %bb118

bb61:                                             ; preds = %bb113, %bb56
  %i62 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i63 = getelementptr inbounds %struct.bz_stream, ptr %i62, i32 0, i32 5
  store i32 5000, ptr %i63, align 8
  %i64 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 1
  %i65 = getelementptr inbounds [5000 x i8], ptr %i64, i64 0, i64 0
  %i66 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i67 = getelementptr inbounds %struct.bz_stream, ptr %i66, i32 0, i32 4
  store ptr %i65, ptr %i67, align 8
  %i68 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i69 = call i32 @BZ2_bzCompress(ptr noundef %i68, i32 noundef 2)
  switch i32 %i69, label %bb73 [
    i32 3, label %bb81
    i32 4, label %bb81
  ]

bb73:                                             ; preds = %bb61
  %i74 = icmp ne ptr %arg, null
  br i1 %i74, label %bb75, label %bb76

bb75:                                             ; preds = %bb73
  store i32 %i69, ptr %arg, align 4
  br label %bb76

bb76:                                             ; preds = %bb75, %bb73
  %i77 = icmp ne ptr %arg1, null
  br i1 %i77, label %bb78, label %bb176

bb78:                                             ; preds = %bb76
  %i79 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 %i69, ptr %i79, align 8
  br label %bb176

bb81:                                             ; preds = %bb61, %bb61
  %i82 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i83 = getelementptr inbounds %struct.bz_stream, ptr %i82, i32 0, i32 5
  %i84 = load i32, ptr %i83, align 8
  %i85 = icmp ult i32 %i84, 5000
  br i1 %i85, label %bb86, label %bb113

bb86:                                             ; preds = %bb81
  %i87 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i88 = getelementptr inbounds %struct.bz_stream, ptr %i87, i32 0, i32 5
  %i89 = load i32, ptr %i88, align 8
  %i90 = sub i32 5000, %i89
  %i91 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 1
  %i92 = getelementptr inbounds [5000 x i8], ptr %i91, i64 0, i64 0
  %i93 = sext i32 %i90 to i64
  %i94 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 0
  %i95 = load ptr, ptr %i94, align 8
  %i96 = call i64 @fwrite(ptr noundef %i92, i64 noundef 1, i64 noundef %i93, ptr noundef %i95)
  %i97 = trunc i64 %i96 to i32
  %i98 = icmp ne i32 %i90, %i97
  br i1 %i98, label %bb104, label %bb99

bb99:                                             ; preds = %bb86
  %i100 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 0
  %i101 = load ptr, ptr %i100, align 8
  %i102 = call i32 @ferror(ptr noundef %i101) #8
  %i103 = icmp ne i32 %i102, 0
  br i1 %i103, label %bb104, label %bb113

bb104:                                            ; preds = %bb99, %bb86
  %i105 = icmp ne ptr %arg, null
  br i1 %i105, label %bb106, label %bb107

bb106:                                            ; preds = %bb104
  store i32 -6, ptr %arg, align 4
  br label %bb107

bb107:                                            ; preds = %bb106, %bb104
  %i108 = icmp ne ptr %arg1, null
  br i1 %i108, label %bb109, label %bb176

bb109:                                            ; preds = %bb107
  %i110 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -6, ptr %i110, align 8
  br label %bb176

bb113:                                            ; preds = %bb99, %bb81
  %i114 = icmp eq i32 %i69, 4
  br i1 %i114, label %bb118, label %bb61

bb118:                                            ; preds = %bb113, %bb56
  %i119 = icmp ne i32 %arg2, 0
  br i1 %i119, label %bb142, label %bb120

bb120:                                            ; preds = %bb118
  %i121 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 0
  %i122 = load ptr, ptr %i121, align 8
  %i123 = call i32 @ferror(ptr noundef %i122) #8
  %i124 = icmp ne i32 %i123, 0
  br i1 %i124, label %bb142, label %bb125

bb125:                                            ; preds = %bb120
  %i126 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 0
  %i127 = load ptr, ptr %i126, align 8
  %i128 = call i32 @fflush(ptr noundef %i127)
  %i129 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 0
  %i130 = load ptr, ptr %i129, align 8
  %i131 = call i32 @ferror(ptr noundef %i130) #8
  %i132 = icmp ne i32 %i131, 0
  br i1 %i132, label %bb133, label %bb142

bb133:                                            ; preds = %bb125
  %i134 = icmp ne ptr %arg, null
  br i1 %i134, label %bb135, label %bb136

bb135:                                            ; preds = %bb133
  store i32 -6, ptr %arg, align 4
  br label %bb136

bb136:                                            ; preds = %bb135, %bb133
  %i137 = icmp ne ptr %arg1, null
  br i1 %i137, label %bb138, label %bb176

bb138:                                            ; preds = %bb136
  %i139 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -6, ptr %i139, align 8
  br label %bb176

bb142:                                            ; preds = %bb54, %bb125, %bb120, %bb118
  %i143 = icmp ne ptr %arg3, null
  br i1 %i143, label %bb144, label %bb148

bb144:                                            ; preds = %bb142
  %i145 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i146 = getelementptr inbounds %struct.bz_stream, ptr %i145, i32 0, i32 2
  %i147 = load i32, ptr %i146, align 4
  store i32 %i147, ptr %arg3, align 4
  br label %bb148

bb148:                                            ; preds = %bb144, %bb142
  %i149 = icmp ne ptr %arg4, null
  br i1 %i149, label %bb150, label %bb154

bb150:                                            ; preds = %bb148
  %i151 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i152 = getelementptr inbounds %struct.bz_stream, ptr %i151, i32 0, i32 3
  %i153 = load i32, ptr %i152, align 8
  store i32 %i153, ptr %arg4, align 4
  br label %bb154

bb154:                                            ; preds = %bb150, %bb148
  %i155 = icmp ne ptr %arg5, null
  br i1 %i155, label %bb156, label %bb160

bb156:                                            ; preds = %bb154
  %i157 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i158 = getelementptr inbounds %struct.bz_stream, ptr %i157, i32 0, i32 6
  %i159 = load i32, ptr %i158, align 4
  store i32 %i159, ptr %arg5, align 4
  br label %bb160

bb160:                                            ; preds = %bb156, %bb154
  %i161 = icmp ne ptr %arg6, null
  br i1 %i161, label %bb162, label %bb166

bb162:                                            ; preds = %bb160
  %i163 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i164 = getelementptr inbounds %struct.bz_stream, ptr %i163, i32 0, i32 7
  %i165 = load i32, ptr %i164, align 8
  store i32 %i165, ptr %arg6, align 4
  br label %bb166

bb166:                                            ; preds = %bb162, %bb160
  %i167 = icmp ne ptr %arg, null
  br i1 %i167, label %bb168, label %bb169

bb168:                                            ; preds = %bb166
  store i32 0, ptr %arg, align 4
  br label %bb169

bb169:                                            ; preds = %bb168, %bb166
  %i170 = icmp ne ptr %arg1, null
  br i1 %i170, label %bb171, label %bb173

bb171:                                            ; preds = %bb169
  %i172 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 0, ptr %i172, align 8
  br label %bb173

bb173:                                            ; preds = %bb171, %bb169
  %i174 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i175 = call i32 @BZ2_bzCompressEnd(ptr noundef %i174)
  call void @free(ptr noundef %arg1) #8
  br label %bb176

bb176:                                            ; preds = %bb136, %bb138, %bb107, %bb109, %bb76, %bb78, %bb37, %bb39, %bb22, %bb24, %bb10, %bb12, %bb173
  ret void
}

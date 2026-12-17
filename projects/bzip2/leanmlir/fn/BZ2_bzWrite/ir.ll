; BZ2_bzWrite (bzlib.c:964-1005), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.bzFile = type { ptr, [5000 x i8], i32, i8, %struct.bz_stream, i32, i8 }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }


define dso_local void @BZ2_bzWrite(ptr noundef %arg, ptr noundef %arg1, ptr noundef %arg2, i32 noundef %arg3) #0 {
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
  %or.cond128 = or i1 %or.cond, %i14
  br i1 %or.cond128, label %bb15, label %bb23

bb15:                                             ; preds = %bb5, %bb7
  %i16 = icmp ne ptr %arg, null
  br i1 %i16, label %bb17, label %bb18

bb17:                                             ; preds = %bb15
  store i32 -2, ptr %arg, align 4
  br label %bb18

bb18:                                             ; preds = %bb17, %bb15
  %i19 = icmp ne ptr %arg1, null
  br i1 %i19, label %bb20, label %bb127

bb20:                                             ; preds = %bb18
  %i21 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -2, ptr %i21, align 8
  br label %bb127

bb23:                                             ; preds = %bb7
  %i24 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 3
  %i25 = load i8, ptr %i24, align 4
  %i26 = icmp ne i8 %i25, 0
  br i1 %i26, label %bb35, label %bb27

bb27:                                             ; preds = %bb23
  %i28 = icmp ne ptr %arg, null
  br i1 %i28, label %bb29, label %bb30

bb29:                                             ; preds = %bb27
  store i32 -1, ptr %arg, align 4
  br label %bb30

bb30:                                             ; preds = %bb29, %bb27
  %i31 = icmp ne ptr %arg1, null
  br i1 %i31, label %bb32, label %bb127

bb32:                                             ; preds = %bb30
  %i33 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -1, ptr %i33, align 8
  br label %bb127

bb35:                                             ; preds = %bb23
  %i36 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 0
  %i37 = load ptr, ptr %i36, align 8
  %i38 = call i32 @ferror(ptr noundef %i37) #8
  %i39 = icmp ne i32 %i38, 0
  br i1 %i39, label %bb40, label %bb48

bb40:                                             ; preds = %bb35
  %i41 = icmp ne ptr %arg, null
  br i1 %i41, label %bb42, label %bb43

bb42:                                             ; preds = %bb40
  store i32 -6, ptr %arg, align 4
  br label %bb43

bb43:                                             ; preds = %bb42, %bb40
  %i44 = icmp ne ptr %arg1, null
  br i1 %i44, label %bb45, label %bb127

bb45:                                             ; preds = %bb43
  %i46 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -6, ptr %i46, align 8
  br label %bb127

bb48:                                             ; preds = %bb35
  %i49 = icmp eq i32 %arg3, 0
  br i1 %i49, label %bb50, label %bb58

bb50:                                             ; preds = %bb48
  %i51 = icmp ne ptr %arg, null
  br i1 %i51, label %bb52, label %bb53

bb52:                                             ; preds = %bb50
  store i32 0, ptr %arg, align 4
  br label %bb53

bb53:                                             ; preds = %bb52, %bb50
  %i54 = icmp ne ptr %arg1, null
  br i1 %i54, label %bb55, label %bb127

bb55:                                             ; preds = %bb53
  %i56 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 0, ptr %i56, align 8
  br label %bb127

bb58:                                             ; preds = %bb48
  %i59 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i60 = getelementptr inbounds %struct.bz_stream, ptr %i59, i32 0, i32 1
  store i32 %arg3, ptr %i60, align 8
  %i61 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i62 = getelementptr inbounds %struct.bz_stream, ptr %i61, i32 0, i32 0
  store ptr %arg2, ptr %i62, align 8
  br label %bb63

bb63:                                             ; preds = %bb113, %bb58
  %i64 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i65 = getelementptr inbounds %struct.bz_stream, ptr %i64, i32 0, i32 5
  store i32 5000, ptr %i65, align 8
  %i66 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 1
  %i67 = getelementptr inbounds [5000 x i8], ptr %i66, i64 0, i64 0
  %i68 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i69 = getelementptr inbounds %struct.bz_stream, ptr %i68, i32 0, i32 4
  store ptr %i67, ptr %i69, align 8
  %i70 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i71 = call i32 @BZ2_bzCompress(ptr noundef %i70, i32 noundef 0)
  %i72 = icmp ne i32 %i71, 1
  br i1 %i72, label %bb73, label %bb81

bb73:                                             ; preds = %bb63
  %i74 = icmp ne ptr %arg, null
  br i1 %i74, label %bb75, label %bb76

bb75:                                             ; preds = %bb73
  store i32 %i71, ptr %arg, align 4
  br label %bb76

bb76:                                             ; preds = %bb75, %bb73
  %i77 = icmp ne ptr %arg1, null
  br i1 %i77, label %bb78, label %bb127

bb78:                                             ; preds = %bb76
  %i79 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 %i71, ptr %i79, align 8
  br label %bb127

bb81:                                             ; preds = %bb63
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
  br i1 %i108, label %bb109, label %bb127

bb109:                                            ; preds = %bb107
  %i110 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 -6, ptr %i110, align 8
  br label %bb127

bb113:                                            ; preds = %bb99, %bb81
  %i114 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 4
  %i115 = getelementptr inbounds %struct.bz_stream, ptr %i114, i32 0, i32 1
  %i116 = load i32, ptr %i115, align 8
  %i117 = icmp eq i32 %i116, 0
  br i1 %i117, label %bb118, label %bb63

bb118:                                            ; preds = %bb113
  %i119 = icmp ne ptr %arg, null
  br i1 %i119, label %bb120, label %bb121

bb120:                                            ; preds = %bb118
  store i32 0, ptr %arg, align 4
  br label %bb121

bb121:                                            ; preds = %bb120, %bb118
  %i122 = icmp ne ptr %arg1, null
  br i1 %i122, label %bb123, label %bb127

bb123:                                            ; preds = %bb121
  %i124 = getelementptr inbounds %struct.bzFile, ptr %arg1, i32 0, i32 5
  store i32 0, ptr %i124, align 8
  br label %bb127

bb127:                                            ; preds = %bb121, %bb123, %bb107, %bb109, %bb76, %bb78, %bb53, %bb55, %bb43, %bb45, %bb30, %bb32, %bb18, %bb20
  ret void
}

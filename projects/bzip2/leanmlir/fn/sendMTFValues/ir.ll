; sendMTFValues (compress.c:238-598), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.EState = type { ptr, i32, i32, i32, ptr, ptr, ptr, i32, ptr, ptr, ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, [256 x i8], [256 x i8], i32, i32, i32, i32, i32, i32, i32, i32, [258 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [258 x [4 x i32]] }

@.str = private unnamed_addr constant [62 x i8] c"    block %d: crc = 0x%08x, combined CRC = 0x%08x, size = %d\0A\00", align 1
@.str.10 = private unnamed_addr constant [10 x i8] c"codes %d\0A\00", align 1
@.str.2 = private unnamed_addr constant [64 x i8] c"      %d in block, %d after MTF & 1-2 coding, %d+2 syms in use\0A\00", align 1
@.str.3 = private unnamed_addr constant [59 x i8] c"      initial group %d, [%d .. %d], has %d syms (%4.1f%%)\0A\00", align 1
@.str.4 = private unnamed_addr constant [41 x i8] c"      pass %d: size is %d, grp uses are \00", align 1
@.str.5 = private unnamed_addr constant [4 x i8] c"%d \00", align 1
@.str.6 = private unnamed_addr constant [2 x i8] c"\0A\00", align 1
@.str.7 = private unnamed_addr constant [26 x i8] c"      bytes: mapping %d, \00", align 1
@.str.8 = private unnamed_addr constant [15 x i8] c"selectors %d, \00", align 1
@.str.9 = private unnamed_addr constant [18 x i8] c"code lengths %d, \00", align 1
@stderr = external global ptr, align 8

define internal void @sendMTFValues(ptr noundef %arg) #0 {
bb:
  %i = alloca [6 x i16], align 2
  %i51 = alloca [6 x i32], align 16
  %i52 = alloca [6 x i8], align 1
  %i53 = alloca [16 x i8], align 16
  %i54 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 10
  %i55 = load ptr, ptr %i54, align 8
  %i56 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 28
  %i57 = load i32, ptr %i56, align 8
  %i58 = icmp sge i32 %i57, 3
  br i1 %i58, label %bb59, label %bb68

bb59:                                             ; preds = %bb
  %i60 = load ptr, ptr @stderr, align 8
  %i61 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 17
  %i62 = load i32, ptr %i61, align 4
  %i63 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 31
  %i64 = load i32, ptr %i63, align 4
  %i65 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 21
  %i66 = load i32, ptr %i65, align 4
  %i67 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i60, ptr noundef @.str.2, i32 noundef %i62, i32 noundef %i64, i32 noundef %i66) #3
  br label %bb68

bb68:                                             ; preds = %bb59, %bb
  %i69 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 21
  %i70 = load i32, ptr %i69, align 4
  %i71 = add nsw i32 %i70, 2
  br label %bb72

bb72:                                             ; preds = %bb86, %bb68
  %.04 = phi i32 [ 0, %bb68 ], [ %i87, %bb86 ]
  %i73 = icmp slt i32 %.04, 6
  br i1 %i73, label %bb75, label %bb88

bb75:                                             ; preds = %bb72, %bb77
  %.01 = phi i32 [ %i84, %bb77 ], [ 0, %bb72 ]
  %i76 = icmp slt i32 %.01, %i71
  br i1 %i76, label %bb77, label %bb86

bb77:                                             ; preds = %bb75
  %i78 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i79 = sext i32 %.04 to i64
  %i80 = getelementptr inbounds [6 x [258 x i8]], ptr %i78, i64 0, i64 %i79
  %i81 = sext i32 %.01 to i64
  %i82 = getelementptr inbounds [258 x i8], ptr %i80, i64 0, i64 %i81
  store i8 15, ptr %i82, align 1
  %i84 = add nsw i32 %.01, 1
  br label %bb75, !llvm.loop !12

bb86:                                             ; preds = %bb75
  %i87 = add nsw i32 %.04, 1
  br label %bb72, !llvm.loop !13

bb88:                                             ; preds = %bb72
  %i89 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 31
  %i90 = load i32, ptr %i89, align 4
  %i91 = icmp sgt i32 %i90, 0
  br i1 %i91, label %bb93, label %bb92

bb92:                                             ; preds = %bb88
  call void @BZ2_bz__AssertH__fail(i32 noundef 3001)
  br label %bb93

bb93:                                             ; preds = %bb92, %bb88
  %i94 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 31
  %i95 = load i32, ptr %i94, align 4
  %i96 = icmp slt i32 %i95, 200
  br i1 %i96, label %bb117, label %bb98

bb98:                                             ; preds = %bb93
  %i99 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 31
  %i100 = load i32, ptr %i99, align 4
  %i101 = icmp slt i32 %i100, 600
  br i1 %i101, label %bb117, label %bb103

bb103:                                            ; preds = %bb98
  %i104 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 31
  %i105 = load i32, ptr %i104, align 4
  %i106 = icmp slt i32 %i105, 1200
  br i1 %i106, label %bb117, label %bb108

bb108:                                            ; preds = %bb103
  %i109 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 31
  %i110 = load i32, ptr %i109, align 4
  %i111 = icmp slt i32 %i110, 2400
  %. = select i1 %i111, i32 5, i32 6
  br label %bb117

bb117:                                            ; preds = %bb98, %bb103, %bb108, %bb93
  %.346 = phi i32 [ 2, %bb93 ], [ 3, %bb98 ], [ %., %bb108 ], [ 4, %bb103 ]
  %i118 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 31
  %i119 = load i32, ptr %i118, align 4
  br label %bb120

bb120:                                            ; preds = %bb195, %bb117
  %.050 = phi i32 [ %i119, %bb117 ], [ %i198, %bb195 ]
  %.049 = phi i32 [ %.346, %bb117 ], [ %i196, %bb195 ]
  %.022 = phi i32 [ 0, %bb117 ], [ %i197, %bb195 ]
  %i121 = icmp sgt i32 %.049, 0
  br i1 %i121, label %bb122, label %bb200

bb122:                                            ; preds = %bb120
  %i123 = sdiv i32 %.050, %.049
  %i124 = sub nsw i32 %.022, 1
  br label %bb125

bb125:                                            ; preds = %bb132, %bb122
  %.047 = phi i32 [ 0, %bb122 ], [ %i138, %bb132 ]
  %.025 = phi i32 [ %i124, %bb122 ], [ %i133, %bb132 ]
  %i126 = icmp slt i32 %.047, %i123
  %i128 = sub nsw i32 %i71, 1
  %i129 = icmp slt i32 %.025, %i128
  %i131 = select i1 %i126, i1 %i129, i1 false
  br i1 %i131, label %bb132, label %bb139

bb132:                                            ; preds = %bb125
  %i133 = add nsw i32 %.025, 1
  %i134 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 32
  %i135 = sext i32 %i133 to i64
  %i136 = getelementptr inbounds [258 x i32], ptr %i134, i64 0, i64 %i135
  %i137 = load i32, ptr %i136, align 4
  %i138 = add nsw i32 %.047, %i137
  br label %bb125, !llvm.loop !14

bb139:                                            ; preds = %bb125
  %i140 = icmp sgt i32 %.025, %.022
  %i142 = icmp ne i32 %.049, %.346
  %or.cond = select i1 %i140, i1 %i142, i1 false
  %i144 = icmp ne i32 %.049, 1
  %or.cond3028 = and i1 %or.cond, %i144
  br i1 %or.cond3028, label %bb145, label %bb156

bb145:                                            ; preds = %bb139
  %i146 = sub nsw i32 %.346, %.049
  %i147 = srem i32 %i146, 2
  %i148 = icmp eq i32 %i147, 1
  br i1 %i148, label %bb149, label %bb156

bb149:                                            ; preds = %bb145
  %i150 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 32
  %i151 = sext i32 %.025 to i64
  %i152 = getelementptr inbounds [258 x i32], ptr %i150, i64 0, i64 %i151
  %i153 = load i32, ptr %i152, align 4
  %i154 = sub nsw i32 %.047, %i153
  %i155 = add nsw i32 %.025, -1
  br label %bb156

bb156:                                            ; preds = %bb149, %bb145, %bb139
  %.148 = phi i32 [ %i154, %bb149 ], [ %.047, %bb145 ], [ %.047, %bb139 ]
  %.126 = phi i32 [ %i155, %bb149 ], [ %.025, %bb145 ], [ %.025, %bb139 ]
  %i157 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 28
  %i158 = load i32, ptr %i157, align 8
  %i159 = icmp sge i32 %i158, 3
  br i1 %i159, label %bb160, label %bb171

bb160:                                            ; preds = %bb156
  %i161 = load ptr, ptr @stderr, align 8
  %i162 = sitofp i32 %.148 to float
  %i163 = fpext float %i162 to double
  %i164 = fmul double 1.000000e+02, %i163
  %i165 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 31
  %i166 = load i32, ptr %i165, align 4
  %i167 = sitofp i32 %i166 to float
  %i168 = fpext float %i167 to double
  %i169 = fdiv double %i164, %i168
  %i170 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i161, ptr noundef @.str.3, i32 noundef %.049, i32 noundef %.022, i32 noundef %.126, i32 noundef %.148, double noundef %i169) #3
  br label %bb171

bb171:                                            ; preds = %bb160, %bb156
  br label %bb172

bb172:                                            ; preds = %bb193, %bb171
  %.12 = phi i32 [ 0, %bb171 ], [ %i194, %bb193 ]
  %i173 = icmp slt i32 %.12, %i71
  br i1 %i173, label %bb174, label %bb195

bb174:                                            ; preds = %bb172
  %i175 = icmp sge i32 %.12, %.022
  %i177 = icmp sle i32 %.12, %.126
  %or.cond3029 = select i1 %i175, i1 %i177, i1 false
  br i1 %or.cond3029, label %bb178, label %bb185

bb178:                                            ; preds = %bb174
  %i179 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i180 = sub nsw i32 %.049, 1
  %i181 = sext i32 %i180 to i64
  %i182 = getelementptr inbounds [6 x [258 x i8]], ptr %i179, i64 0, i64 %i181
  %i183 = sext i32 %.12 to i64
  %i184 = getelementptr inbounds [258 x i8], ptr %i182, i64 0, i64 %i183
  store i8 0, ptr %i184, align 1
  br label %bb193

bb185:                                            ; preds = %bb174
  %i186 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i187 = sub nsw i32 %.049, 1
  %i188 = sext i32 %i187 to i64
  %i189 = getelementptr inbounds [6 x [258 x i8]], ptr %i186, i64 0, i64 %i188
  %i190 = sext i32 %.12 to i64
  %i191 = getelementptr inbounds [258 x i8], ptr %i189, i64 0, i64 %i190
  store i8 15, ptr %i191, align 1
  br label %bb193

bb193:                                            ; preds = %bb178, %bb185
  %i194 = add nsw i32 %.12, 1
  br label %bb172, !llvm.loop !15

bb195:                                            ; preds = %bb172
  %i196 = add nsw i32 %.049, -1
  %i197 = add nsw i32 %.126, 1
  %i198 = sub nsw i32 %.050, %.148
  br label %bb120, !llvm.loop !16

bb200:                                            ; preds = %bb120, %bb2108
  %.035 = phi i32 [ %.136, %bb2108 ], [ undef, %bb120 ]
  %.034 = phi i32 [ %i2109, %bb2108 ], [ 0, %bb120 ]
  %i201 = icmp slt i32 %.034, 4
  br i1 %i201, label %bb203, label %bb2110

bb203:                                            ; preds = %bb200, %bb205
  %.15 = phi i32 [ %i209, %bb205 ], [ 0, %bb200 ]
  %i204 = icmp slt i32 %.15, 6
  br i1 %i204, label %bb205, label %bb211

bb205:                                            ; preds = %bb203
  %i206 = sext i32 %.15 to i64
  %i207 = getelementptr inbounds [6 x i32], ptr %i51, i64 0, i64 %i206
  store i32 0, ptr %i207, align 4
  %i209 = add nsw i32 %.15, 1
  br label %bb203, !llvm.loop !17

bb211:                                            ; preds = %bb203, %bb225
  %.26 = phi i32 [ %i226, %bb225 ], [ 0, %bb203 ]
  %i212 = icmp slt i32 %.26, %.346
  br i1 %i212, label %bb214, label %bb227

bb214:                                            ; preds = %bb211, %bb216
  %.23 = phi i32 [ %i223, %bb216 ], [ 0, %bb211 ]
  %i215 = icmp slt i32 %.23, %i71
  br i1 %i215, label %bb216, label %bb225

bb216:                                            ; preds = %bb214
  %i217 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i218 = sext i32 %.26 to i64
  %i219 = getelementptr inbounds [6 x [258 x i32]], ptr %i217, i64 0, i64 %i218
  %i220 = sext i32 %.23 to i64
  %i221 = getelementptr inbounds [258 x i32], ptr %i219, i64 0, i64 %i220
  store i32 0, ptr %i221, align 4
  %i223 = add nsw i32 %.23, 1
  br label %bb214, !llvm.loop !18

bb225:                                            ; preds = %bb214
  %i226 = add nsw i32 %.26, 1
  br label %bb211, !llvm.loop !19

bb227:                                            ; preds = %bb211
  %i228 = icmp eq i32 %.346, 6
  br i1 %i228, label %bb230, label %bb290

bb230:                                            ; preds = %bb227, %bb232
  %.3 = phi i32 [ %i288, %bb232 ], [ 0, %bb227 ]
  %i231 = icmp slt i32 %.3, %i71
  br i1 %i231, label %bb232, label %bb290

bb232:                                            ; preds = %bb230
  %i233 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i234 = getelementptr inbounds [6 x [258 x i8]], ptr %i233, i64 0, i64 1
  %i235 = sext i32 %.3 to i64
  %i236 = getelementptr inbounds [258 x i8], ptr %i234, i64 0, i64 %i235
  %i237 = load i8, ptr %i236, align 1
  %i238 = zext i8 %i237 to i32
  %i239 = shl i32 %i238, 16
  %i240 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i241 = getelementptr inbounds [6 x [258 x i8]], ptr %i240, i64 0, i64 0
  %i242 = sext i32 %.3 to i64
  %i243 = getelementptr inbounds [258 x i8], ptr %i241, i64 0, i64 %i242
  %i244 = load i8, ptr %i243, align 1
  %i245 = zext i8 %i244 to i32
  %i246 = or i32 %i239, %i245
  %i247 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i248 = sext i32 %.3 to i64
  %i249 = getelementptr inbounds [258 x [4 x i32]], ptr %i247, i64 0, i64 %i248
  %i250 = getelementptr inbounds [4 x i32], ptr %i249, i64 0, i64 0
  store i32 %i246, ptr %i250, align 8
  %i251 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i252 = getelementptr inbounds [6 x [258 x i8]], ptr %i251, i64 0, i64 3
  %i253 = sext i32 %.3 to i64
  %i254 = getelementptr inbounds [258 x i8], ptr %i252, i64 0, i64 %i253
  %i255 = load i8, ptr %i254, align 1
  %i256 = zext i8 %i255 to i32
  %i257 = shl i32 %i256, 16
  %i258 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i259 = getelementptr inbounds [6 x [258 x i8]], ptr %i258, i64 0, i64 2
  %i260 = sext i32 %.3 to i64
  %i261 = getelementptr inbounds [258 x i8], ptr %i259, i64 0, i64 %i260
  %i262 = load i8, ptr %i261, align 1
  %i263 = zext i8 %i262 to i32
  %i264 = or i32 %i257, %i263
  %i265 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i266 = sext i32 %.3 to i64
  %i267 = getelementptr inbounds [258 x [4 x i32]], ptr %i265, i64 0, i64 %i266
  %i268 = getelementptr inbounds [4 x i32], ptr %i267, i64 0, i64 1
  store i32 %i264, ptr %i268, align 4
  %i269 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i270 = getelementptr inbounds [6 x [258 x i8]], ptr %i269, i64 0, i64 5
  %i271 = sext i32 %.3 to i64
  %i272 = getelementptr inbounds [258 x i8], ptr %i270, i64 0, i64 %i271
  %i273 = load i8, ptr %i272, align 1
  %i274 = zext i8 %i273 to i32
  %i275 = shl i32 %i274, 16
  %i276 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i277 = getelementptr inbounds [6 x [258 x i8]], ptr %i276, i64 0, i64 4
  %i278 = sext i32 %.3 to i64
  %i279 = getelementptr inbounds [258 x i8], ptr %i277, i64 0, i64 %i278
  %i280 = load i8, ptr %i279, align 1
  %i281 = zext i8 %i280 to i32
  %i282 = or i32 %i275, %i281
  %i283 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i284 = sext i32 %.3 to i64
  %i285 = getelementptr inbounds [258 x [4 x i32]], ptr %i283, i64 0, i64 %i284
  %i286 = getelementptr inbounds [4 x i32], ptr %i285, i64 0, i64 2
  store i32 %i282, ptr %i286, align 8
  %i288 = add nsw i32 %.3, 1
  br label %bb230, !llvm.loop !20

bb290:                                            ; preds = %bb230, %bb227
  br label %bb291

bb291:                                            ; preds = %bb2069, %bb290
  %.136 = phi i32 [ 0, %bb290 ], [ %i1495, %bb2069 ]
  %.029 = phi i32 [ 0, %bb290 ], [ %i1486, %bb2069 ]
  %.123 = phi i32 [ 0, %bb290 ], [ %i2070, %bb2069 ]
  %i292 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 31
  %i293 = load i32, ptr %i292, align 4
  %i294 = icmp sge i32 %.123, %i293
  br i1 %i294, label %bb2071, label %bb296

bb296:                                            ; preds = %bb291
  %i297 = add nsw i32 %.123, 50
  %i298 = sub nsw i32 %i297, 1
  %i299 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 31
  %i300 = load i32, ptr %i299, align 4
  %i301 = icmp sge i32 %i298, %i300
  br i1 %i301, label %bb302, label %bb306

bb302:                                            ; preds = %bb296
  %i303 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 31
  %i304 = load i32, ptr %i303, align 4
  %i305 = sub nsw i32 %i304, 1
  br label %bb306

bb306:                                            ; preds = %bb302, %bb296
  %.227 = phi i32 [ %i305, %bb302 ], [ %i298, %bb296 ]
  br label %bb307

bb307:                                            ; preds = %bb309, %bb306
  %.37 = phi i32 [ 0, %bb306 ], [ %i313, %bb309 ]
  %i308 = icmp slt i32 %.37, 6
  br i1 %i308, label %bb309, label %bb314

bb309:                                            ; preds = %bb307
  %i310 = sext i32 %.37 to i64
  %i311 = getelementptr inbounds [6 x i16], ptr %i, i64 0, i64 %i310
  store i16 0, ptr %i311, align 2
  %i313 = add nsw i32 %.37, 1
  br label %bb307, !llvm.loop !21

bb314:                                            ; preds = %bb307
  %i315 = icmp eq i32 %.346, 6
  br i1 %i315, label %bb316, label %bb1439

bb316:                                            ; preds = %bb314
  %i317 = sub nsw i32 %.227, %.123
  %i318 = add nsw i32 %i317, 1
  %i319 = icmp eq i32 50, %i318
  br i1 %i319, label %bb320, label %bb1439

bb320:                                            ; preds = %bb316
  %i321 = add nsw i32 %.123, 0
  %i322 = sext i32 %i321 to i64
  %i323 = getelementptr inbounds i16, ptr %i55, i64 %i322
  %i324 = load i16, ptr %i323, align 2
  %i325 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i326 = zext i16 %i324 to i64
  %i327 = getelementptr inbounds [258 x [4 x i32]], ptr %i325, i64 0, i64 %i326
  %i328 = getelementptr inbounds [4 x i32], ptr %i327, i64 0, i64 0
  %i329 = load i32, ptr %i328, align 8
  %i330 = add i32 0, %i329
  %i331 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i332 = zext i16 %i324 to i64
  %i333 = getelementptr inbounds [258 x [4 x i32]], ptr %i331, i64 0, i64 %i332
  %i334 = getelementptr inbounds [4 x i32], ptr %i333, i64 0, i64 1
  %i335 = load i32, ptr %i334, align 4
  %i336 = add i32 0, %i335
  %i337 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i338 = zext i16 %i324 to i64
  %i339 = getelementptr inbounds [258 x [4 x i32]], ptr %i337, i64 0, i64 %i338
  %i340 = getelementptr inbounds [4 x i32], ptr %i339, i64 0, i64 2
  %i341 = load i32, ptr %i340, align 8
  %i342 = add i32 0, %i341
  %i343 = add nsw i32 %.123, 1
  %i344 = sext i32 %i343 to i64
  %i345 = getelementptr inbounds i16, ptr %i55, i64 %i344
  %i346 = load i16, ptr %i345, align 2
  %i347 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i348 = zext i16 %i346 to i64
  %i349 = getelementptr inbounds [258 x [4 x i32]], ptr %i347, i64 0, i64 %i348
  %i350 = getelementptr inbounds [4 x i32], ptr %i349, i64 0, i64 0
  %i351 = load i32, ptr %i350, align 8
  %i352 = add i32 %i330, %i351
  %i353 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i354 = zext i16 %i346 to i64
  %i355 = getelementptr inbounds [258 x [4 x i32]], ptr %i353, i64 0, i64 %i354
  %i356 = getelementptr inbounds [4 x i32], ptr %i355, i64 0, i64 1
  %i357 = load i32, ptr %i356, align 4
  %i358 = add i32 %i336, %i357
  %i359 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i360 = zext i16 %i346 to i64
  %i361 = getelementptr inbounds [258 x [4 x i32]], ptr %i359, i64 0, i64 %i360
  %i362 = getelementptr inbounds [4 x i32], ptr %i361, i64 0, i64 2
  %i363 = load i32, ptr %i362, align 8
  %i364 = add i32 %i342, %i363
  %i365 = add nsw i32 %.123, 2
  %i366 = sext i32 %i365 to i64
  %i367 = getelementptr inbounds i16, ptr %i55, i64 %i366
  %i368 = load i16, ptr %i367, align 2
  %i369 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i370 = zext i16 %i368 to i64
  %i371 = getelementptr inbounds [258 x [4 x i32]], ptr %i369, i64 0, i64 %i370
  %i372 = getelementptr inbounds [4 x i32], ptr %i371, i64 0, i64 0
  %i373 = load i32, ptr %i372, align 8
  %i374 = add i32 %i352, %i373
  %i375 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i376 = zext i16 %i368 to i64
  %i377 = getelementptr inbounds [258 x [4 x i32]], ptr %i375, i64 0, i64 %i376
  %i378 = getelementptr inbounds [4 x i32], ptr %i377, i64 0, i64 1
  %i379 = load i32, ptr %i378, align 4
  %i380 = add i32 %i358, %i379
  %i381 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i382 = zext i16 %i368 to i64
  %i383 = getelementptr inbounds [258 x [4 x i32]], ptr %i381, i64 0, i64 %i382
  %i384 = getelementptr inbounds [4 x i32], ptr %i383, i64 0, i64 2
  %i385 = load i32, ptr %i384, align 8
  %i386 = add i32 %i364, %i385
  %i387 = add nsw i32 %.123, 3
  %i388 = sext i32 %i387 to i64
  %i389 = getelementptr inbounds i16, ptr %i55, i64 %i388
  %i390 = load i16, ptr %i389, align 2
  %i391 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i392 = zext i16 %i390 to i64
  %i393 = getelementptr inbounds [258 x [4 x i32]], ptr %i391, i64 0, i64 %i392
  %i394 = getelementptr inbounds [4 x i32], ptr %i393, i64 0, i64 0
  %i395 = load i32, ptr %i394, align 8
  %i396 = add i32 %i374, %i395
  %i397 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i398 = zext i16 %i390 to i64
  %i399 = getelementptr inbounds [258 x [4 x i32]], ptr %i397, i64 0, i64 %i398
  %i400 = getelementptr inbounds [4 x i32], ptr %i399, i64 0, i64 1
  %i401 = load i32, ptr %i400, align 4
  %i402 = add i32 %i380, %i401
  %i403 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i404 = zext i16 %i390 to i64
  %i405 = getelementptr inbounds [258 x [4 x i32]], ptr %i403, i64 0, i64 %i404
  %i406 = getelementptr inbounds [4 x i32], ptr %i405, i64 0, i64 2
  %i407 = load i32, ptr %i406, align 8
  %i408 = add i32 %i386, %i407
  %i409 = add nsw i32 %.123, 4
  %i410 = sext i32 %i409 to i64
  %i411 = getelementptr inbounds i16, ptr %i55, i64 %i410
  %i412 = load i16, ptr %i411, align 2
  %i413 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i414 = zext i16 %i412 to i64
  %i415 = getelementptr inbounds [258 x [4 x i32]], ptr %i413, i64 0, i64 %i414
  %i416 = getelementptr inbounds [4 x i32], ptr %i415, i64 0, i64 0
  %i417 = load i32, ptr %i416, align 8
  %i418 = add i32 %i396, %i417
  %i419 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i420 = zext i16 %i412 to i64
  %i421 = getelementptr inbounds [258 x [4 x i32]], ptr %i419, i64 0, i64 %i420
  %i422 = getelementptr inbounds [4 x i32], ptr %i421, i64 0, i64 1
  %i423 = load i32, ptr %i422, align 4
  %i424 = add i32 %i402, %i423
  %i425 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i426 = zext i16 %i412 to i64
  %i427 = getelementptr inbounds [258 x [4 x i32]], ptr %i425, i64 0, i64 %i426
  %i428 = getelementptr inbounds [4 x i32], ptr %i427, i64 0, i64 2
  %i429 = load i32, ptr %i428, align 8
  %i430 = add i32 %i408, %i429
  %i431 = add nsw i32 %.123, 5
  %i432 = sext i32 %i431 to i64
  %i433 = getelementptr inbounds i16, ptr %i55, i64 %i432
  %i434 = load i16, ptr %i433, align 2
  %i435 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i436 = zext i16 %i434 to i64
  %i437 = getelementptr inbounds [258 x [4 x i32]], ptr %i435, i64 0, i64 %i436
  %i438 = getelementptr inbounds [4 x i32], ptr %i437, i64 0, i64 0
  %i439 = load i32, ptr %i438, align 8
  %i440 = add i32 %i418, %i439
  %i441 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i442 = zext i16 %i434 to i64
  %i443 = getelementptr inbounds [258 x [4 x i32]], ptr %i441, i64 0, i64 %i442
  %i444 = getelementptr inbounds [4 x i32], ptr %i443, i64 0, i64 1
  %i445 = load i32, ptr %i444, align 4
  %i446 = add i32 %i424, %i445
  %i447 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i448 = zext i16 %i434 to i64
  %i449 = getelementptr inbounds [258 x [4 x i32]], ptr %i447, i64 0, i64 %i448
  %i450 = getelementptr inbounds [4 x i32], ptr %i449, i64 0, i64 2
  %i451 = load i32, ptr %i450, align 8
  %i452 = add i32 %i430, %i451
  %i453 = add nsw i32 %.123, 6
  %i454 = sext i32 %i453 to i64
  %i455 = getelementptr inbounds i16, ptr %i55, i64 %i454
  %i456 = load i16, ptr %i455, align 2
  %i457 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i458 = zext i16 %i456 to i64
  %i459 = getelementptr inbounds [258 x [4 x i32]], ptr %i457, i64 0, i64 %i458
  %i460 = getelementptr inbounds [4 x i32], ptr %i459, i64 0, i64 0
  %i461 = load i32, ptr %i460, align 8
  %i462 = add i32 %i440, %i461
  %i463 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i464 = zext i16 %i456 to i64
  %i465 = getelementptr inbounds [258 x [4 x i32]], ptr %i463, i64 0, i64 %i464
  %i466 = getelementptr inbounds [4 x i32], ptr %i465, i64 0, i64 1
  %i467 = load i32, ptr %i466, align 4
  %i468 = add i32 %i446, %i467
  %i469 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i470 = zext i16 %i456 to i64
  %i471 = getelementptr inbounds [258 x [4 x i32]], ptr %i469, i64 0, i64 %i470
  %i472 = getelementptr inbounds [4 x i32], ptr %i471, i64 0, i64 2
  %i473 = load i32, ptr %i472, align 8
  %i474 = add i32 %i452, %i473
  %i475 = add nsw i32 %.123, 7
  %i476 = sext i32 %i475 to i64
  %i477 = getelementptr inbounds i16, ptr %i55, i64 %i476
  %i478 = load i16, ptr %i477, align 2
  %i479 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i480 = zext i16 %i478 to i64
  %i481 = getelementptr inbounds [258 x [4 x i32]], ptr %i479, i64 0, i64 %i480
  %i482 = getelementptr inbounds [4 x i32], ptr %i481, i64 0, i64 0
  %i483 = load i32, ptr %i482, align 8
  %i484 = add i32 %i462, %i483
  %i485 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i486 = zext i16 %i478 to i64
  %i487 = getelementptr inbounds [258 x [4 x i32]], ptr %i485, i64 0, i64 %i486
  %i488 = getelementptr inbounds [4 x i32], ptr %i487, i64 0, i64 1
  %i489 = load i32, ptr %i488, align 4
  %i490 = add i32 %i468, %i489
  %i491 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i492 = zext i16 %i478 to i64
  %i493 = getelementptr inbounds [258 x [4 x i32]], ptr %i491, i64 0, i64 %i492
  %i494 = getelementptr inbounds [4 x i32], ptr %i493, i64 0, i64 2
  %i495 = load i32, ptr %i494, align 8
  %i496 = add i32 %i474, %i495
  %i497 = add nsw i32 %.123, 8
  %i498 = sext i32 %i497 to i64
  %i499 = getelementptr inbounds i16, ptr %i55, i64 %i498
  %i500 = load i16, ptr %i499, align 2
  %i501 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i502 = zext i16 %i500 to i64
  %i503 = getelementptr inbounds [258 x [4 x i32]], ptr %i501, i64 0, i64 %i502
  %i504 = getelementptr inbounds [4 x i32], ptr %i503, i64 0, i64 0
  %i505 = load i32, ptr %i504, align 8
  %i506 = add i32 %i484, %i505
  %i507 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i508 = zext i16 %i500 to i64
  %i509 = getelementptr inbounds [258 x [4 x i32]], ptr %i507, i64 0, i64 %i508
  %i510 = getelementptr inbounds [4 x i32], ptr %i509, i64 0, i64 1
  %i511 = load i32, ptr %i510, align 4
  %i512 = add i32 %i490, %i511
  %i513 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i514 = zext i16 %i500 to i64
  %i515 = getelementptr inbounds [258 x [4 x i32]], ptr %i513, i64 0, i64 %i514
  %i516 = getelementptr inbounds [4 x i32], ptr %i515, i64 0, i64 2
  %i517 = load i32, ptr %i516, align 8
  %i518 = add i32 %i496, %i517
  %i519 = add nsw i32 %.123, 9
  %i520 = sext i32 %i519 to i64
  %i521 = getelementptr inbounds i16, ptr %i55, i64 %i520
  %i522 = load i16, ptr %i521, align 2
  %i523 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i524 = zext i16 %i522 to i64
  %i525 = getelementptr inbounds [258 x [4 x i32]], ptr %i523, i64 0, i64 %i524
  %i526 = getelementptr inbounds [4 x i32], ptr %i525, i64 0, i64 0
  %i527 = load i32, ptr %i526, align 8
  %i528 = add i32 %i506, %i527
  %i529 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i530 = zext i16 %i522 to i64
  %i531 = getelementptr inbounds [258 x [4 x i32]], ptr %i529, i64 0, i64 %i530
  %i532 = getelementptr inbounds [4 x i32], ptr %i531, i64 0, i64 1
  %i533 = load i32, ptr %i532, align 4
  %i534 = add i32 %i512, %i533
  %i535 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i536 = zext i16 %i522 to i64
  %i537 = getelementptr inbounds [258 x [4 x i32]], ptr %i535, i64 0, i64 %i536
  %i538 = getelementptr inbounds [4 x i32], ptr %i537, i64 0, i64 2
  %i539 = load i32, ptr %i538, align 8
  %i540 = add i32 %i518, %i539
  %i541 = add nsw i32 %.123, 10
  %i542 = sext i32 %i541 to i64
  %i543 = getelementptr inbounds i16, ptr %i55, i64 %i542
  %i544 = load i16, ptr %i543, align 2
  %i545 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i546 = zext i16 %i544 to i64
  %i547 = getelementptr inbounds [258 x [4 x i32]], ptr %i545, i64 0, i64 %i546
  %i548 = getelementptr inbounds [4 x i32], ptr %i547, i64 0, i64 0
  %i549 = load i32, ptr %i548, align 8
  %i550 = add i32 %i528, %i549
  %i551 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i552 = zext i16 %i544 to i64
  %i553 = getelementptr inbounds [258 x [4 x i32]], ptr %i551, i64 0, i64 %i552
  %i554 = getelementptr inbounds [4 x i32], ptr %i553, i64 0, i64 1
  %i555 = load i32, ptr %i554, align 4
  %i556 = add i32 %i534, %i555
  %i557 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i558 = zext i16 %i544 to i64
  %i559 = getelementptr inbounds [258 x [4 x i32]], ptr %i557, i64 0, i64 %i558
  %i560 = getelementptr inbounds [4 x i32], ptr %i559, i64 0, i64 2
  %i561 = load i32, ptr %i560, align 8
  %i562 = add i32 %i540, %i561
  %i563 = add nsw i32 %.123, 11
  %i564 = sext i32 %i563 to i64
  %i565 = getelementptr inbounds i16, ptr %i55, i64 %i564
  %i566 = load i16, ptr %i565, align 2
  %i567 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i568 = zext i16 %i566 to i64
  %i569 = getelementptr inbounds [258 x [4 x i32]], ptr %i567, i64 0, i64 %i568
  %i570 = getelementptr inbounds [4 x i32], ptr %i569, i64 0, i64 0
  %i571 = load i32, ptr %i570, align 8
  %i572 = add i32 %i550, %i571
  %i573 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i574 = zext i16 %i566 to i64
  %i575 = getelementptr inbounds [258 x [4 x i32]], ptr %i573, i64 0, i64 %i574
  %i576 = getelementptr inbounds [4 x i32], ptr %i575, i64 0, i64 1
  %i577 = load i32, ptr %i576, align 4
  %i578 = add i32 %i556, %i577
  %i579 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i580 = zext i16 %i566 to i64
  %i581 = getelementptr inbounds [258 x [4 x i32]], ptr %i579, i64 0, i64 %i580
  %i582 = getelementptr inbounds [4 x i32], ptr %i581, i64 0, i64 2
  %i583 = load i32, ptr %i582, align 8
  %i584 = add i32 %i562, %i583
  %i585 = add nsw i32 %.123, 12
  %i586 = sext i32 %i585 to i64
  %i587 = getelementptr inbounds i16, ptr %i55, i64 %i586
  %i588 = load i16, ptr %i587, align 2
  %i589 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i590 = zext i16 %i588 to i64
  %i591 = getelementptr inbounds [258 x [4 x i32]], ptr %i589, i64 0, i64 %i590
  %i592 = getelementptr inbounds [4 x i32], ptr %i591, i64 0, i64 0
  %i593 = load i32, ptr %i592, align 8
  %i594 = add i32 %i572, %i593
  %i595 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i596 = zext i16 %i588 to i64
  %i597 = getelementptr inbounds [258 x [4 x i32]], ptr %i595, i64 0, i64 %i596
  %i598 = getelementptr inbounds [4 x i32], ptr %i597, i64 0, i64 1
  %i599 = load i32, ptr %i598, align 4
  %i600 = add i32 %i578, %i599
  %i601 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i602 = zext i16 %i588 to i64
  %i603 = getelementptr inbounds [258 x [4 x i32]], ptr %i601, i64 0, i64 %i602
  %i604 = getelementptr inbounds [4 x i32], ptr %i603, i64 0, i64 2
  %i605 = load i32, ptr %i604, align 8
  %i606 = add i32 %i584, %i605
  %i607 = add nsw i32 %.123, 13
  %i608 = sext i32 %i607 to i64
  %i609 = getelementptr inbounds i16, ptr %i55, i64 %i608
  %i610 = load i16, ptr %i609, align 2
  %i611 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i612 = zext i16 %i610 to i64
  %i613 = getelementptr inbounds [258 x [4 x i32]], ptr %i611, i64 0, i64 %i612
  %i614 = getelementptr inbounds [4 x i32], ptr %i613, i64 0, i64 0
  %i615 = load i32, ptr %i614, align 8
  %i616 = add i32 %i594, %i615
  %i617 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i618 = zext i16 %i610 to i64
  %i619 = getelementptr inbounds [258 x [4 x i32]], ptr %i617, i64 0, i64 %i618
  %i620 = getelementptr inbounds [4 x i32], ptr %i619, i64 0, i64 1
  %i621 = load i32, ptr %i620, align 4
  %i622 = add i32 %i600, %i621
  %i623 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i624 = zext i16 %i610 to i64
  %i625 = getelementptr inbounds [258 x [4 x i32]], ptr %i623, i64 0, i64 %i624
  %i626 = getelementptr inbounds [4 x i32], ptr %i625, i64 0, i64 2
  %i627 = load i32, ptr %i626, align 8
  %i628 = add i32 %i606, %i627
  %i629 = add nsw i32 %.123, 14
  %i630 = sext i32 %i629 to i64
  %i631 = getelementptr inbounds i16, ptr %i55, i64 %i630
  %i632 = load i16, ptr %i631, align 2
  %i633 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i634 = zext i16 %i632 to i64
  %i635 = getelementptr inbounds [258 x [4 x i32]], ptr %i633, i64 0, i64 %i634
  %i636 = getelementptr inbounds [4 x i32], ptr %i635, i64 0, i64 0
  %i637 = load i32, ptr %i636, align 8
  %i638 = add i32 %i616, %i637
  %i639 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i640 = zext i16 %i632 to i64
  %i641 = getelementptr inbounds [258 x [4 x i32]], ptr %i639, i64 0, i64 %i640
  %i642 = getelementptr inbounds [4 x i32], ptr %i641, i64 0, i64 1
  %i643 = load i32, ptr %i642, align 4
  %i644 = add i32 %i622, %i643
  %i645 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i646 = zext i16 %i632 to i64
  %i647 = getelementptr inbounds [258 x [4 x i32]], ptr %i645, i64 0, i64 %i646
  %i648 = getelementptr inbounds [4 x i32], ptr %i647, i64 0, i64 2
  %i649 = load i32, ptr %i648, align 8
  %i650 = add i32 %i628, %i649
  %i651 = add nsw i32 %.123, 15
  %i652 = sext i32 %i651 to i64
  %i653 = getelementptr inbounds i16, ptr %i55, i64 %i652
  %i654 = load i16, ptr %i653, align 2
  %i655 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i656 = zext i16 %i654 to i64
  %i657 = getelementptr inbounds [258 x [4 x i32]], ptr %i655, i64 0, i64 %i656
  %i658 = getelementptr inbounds [4 x i32], ptr %i657, i64 0, i64 0
  %i659 = load i32, ptr %i658, align 8
  %i660 = add i32 %i638, %i659
  %i661 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i662 = zext i16 %i654 to i64
  %i663 = getelementptr inbounds [258 x [4 x i32]], ptr %i661, i64 0, i64 %i662
  %i664 = getelementptr inbounds [4 x i32], ptr %i663, i64 0, i64 1
  %i665 = load i32, ptr %i664, align 4
  %i666 = add i32 %i644, %i665
  %i667 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i668 = zext i16 %i654 to i64
  %i669 = getelementptr inbounds [258 x [4 x i32]], ptr %i667, i64 0, i64 %i668
  %i670 = getelementptr inbounds [4 x i32], ptr %i669, i64 0, i64 2
  %i671 = load i32, ptr %i670, align 8
  %i672 = add i32 %i650, %i671
  %i673 = add nsw i32 %.123, 16
  %i674 = sext i32 %i673 to i64
  %i675 = getelementptr inbounds i16, ptr %i55, i64 %i674
  %i676 = load i16, ptr %i675, align 2
  %i677 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i678 = zext i16 %i676 to i64
  %i679 = getelementptr inbounds [258 x [4 x i32]], ptr %i677, i64 0, i64 %i678
  %i680 = getelementptr inbounds [4 x i32], ptr %i679, i64 0, i64 0
  %i681 = load i32, ptr %i680, align 8
  %i682 = add i32 %i660, %i681
  %i683 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i684 = zext i16 %i676 to i64
  %i685 = getelementptr inbounds [258 x [4 x i32]], ptr %i683, i64 0, i64 %i684
  %i686 = getelementptr inbounds [4 x i32], ptr %i685, i64 0, i64 1
  %i687 = load i32, ptr %i686, align 4
  %i688 = add i32 %i666, %i687
  %i689 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i690 = zext i16 %i676 to i64
  %i691 = getelementptr inbounds [258 x [4 x i32]], ptr %i689, i64 0, i64 %i690
  %i692 = getelementptr inbounds [4 x i32], ptr %i691, i64 0, i64 2
  %i693 = load i32, ptr %i692, align 8
  %i694 = add i32 %i672, %i693
  %i695 = add nsw i32 %.123, 17
  %i696 = sext i32 %i695 to i64
  %i697 = getelementptr inbounds i16, ptr %i55, i64 %i696
  %i698 = load i16, ptr %i697, align 2
  %i699 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i700 = zext i16 %i698 to i64
  %i701 = getelementptr inbounds [258 x [4 x i32]], ptr %i699, i64 0, i64 %i700
  %i702 = getelementptr inbounds [4 x i32], ptr %i701, i64 0, i64 0
  %i703 = load i32, ptr %i702, align 8
  %i704 = add i32 %i682, %i703
  %i705 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i706 = zext i16 %i698 to i64
  %i707 = getelementptr inbounds [258 x [4 x i32]], ptr %i705, i64 0, i64 %i706
  %i708 = getelementptr inbounds [4 x i32], ptr %i707, i64 0, i64 1
  %i709 = load i32, ptr %i708, align 4
  %i710 = add i32 %i688, %i709
  %i711 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i712 = zext i16 %i698 to i64
  %i713 = getelementptr inbounds [258 x [4 x i32]], ptr %i711, i64 0, i64 %i712
  %i714 = getelementptr inbounds [4 x i32], ptr %i713, i64 0, i64 2
  %i715 = load i32, ptr %i714, align 8
  %i716 = add i32 %i694, %i715
  %i717 = add nsw i32 %.123, 18
  %i718 = sext i32 %i717 to i64
  %i719 = getelementptr inbounds i16, ptr %i55, i64 %i718
  %i720 = load i16, ptr %i719, align 2
  %i721 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i722 = zext i16 %i720 to i64
  %i723 = getelementptr inbounds [258 x [4 x i32]], ptr %i721, i64 0, i64 %i722
  %i724 = getelementptr inbounds [4 x i32], ptr %i723, i64 0, i64 0
  %i725 = load i32, ptr %i724, align 8
  %i726 = add i32 %i704, %i725
  %i727 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i728 = zext i16 %i720 to i64
  %i729 = getelementptr inbounds [258 x [4 x i32]], ptr %i727, i64 0, i64 %i728
  %i730 = getelementptr inbounds [4 x i32], ptr %i729, i64 0, i64 1
  %i731 = load i32, ptr %i730, align 4
  %i732 = add i32 %i710, %i731
  %i733 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i734 = zext i16 %i720 to i64
  %i735 = getelementptr inbounds [258 x [4 x i32]], ptr %i733, i64 0, i64 %i734
  %i736 = getelementptr inbounds [4 x i32], ptr %i735, i64 0, i64 2
  %i737 = load i32, ptr %i736, align 8
  %i738 = add i32 %i716, %i737
  %i739 = add nsw i32 %.123, 19
  %i740 = sext i32 %i739 to i64
  %i741 = getelementptr inbounds i16, ptr %i55, i64 %i740
  %i742 = load i16, ptr %i741, align 2
  %i743 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i744 = zext i16 %i742 to i64
  %i745 = getelementptr inbounds [258 x [4 x i32]], ptr %i743, i64 0, i64 %i744
  %i746 = getelementptr inbounds [4 x i32], ptr %i745, i64 0, i64 0
  %i747 = load i32, ptr %i746, align 8
  %i748 = add i32 %i726, %i747
  %i749 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i750 = zext i16 %i742 to i64
  %i751 = getelementptr inbounds [258 x [4 x i32]], ptr %i749, i64 0, i64 %i750
  %i752 = getelementptr inbounds [4 x i32], ptr %i751, i64 0, i64 1
  %i753 = load i32, ptr %i752, align 4
  %i754 = add i32 %i732, %i753
  %i755 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i756 = zext i16 %i742 to i64
  %i757 = getelementptr inbounds [258 x [4 x i32]], ptr %i755, i64 0, i64 %i756
  %i758 = getelementptr inbounds [4 x i32], ptr %i757, i64 0, i64 2
  %i759 = load i32, ptr %i758, align 8
  %i760 = add i32 %i738, %i759
  %i761 = add nsw i32 %.123, 20
  %i762 = sext i32 %i761 to i64
  %i763 = getelementptr inbounds i16, ptr %i55, i64 %i762
  %i764 = load i16, ptr %i763, align 2
  %i765 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i766 = zext i16 %i764 to i64
  %i767 = getelementptr inbounds [258 x [4 x i32]], ptr %i765, i64 0, i64 %i766
  %i768 = getelementptr inbounds [4 x i32], ptr %i767, i64 0, i64 0
  %i769 = load i32, ptr %i768, align 8
  %i770 = add i32 %i748, %i769
  %i771 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i772 = zext i16 %i764 to i64
  %i773 = getelementptr inbounds [258 x [4 x i32]], ptr %i771, i64 0, i64 %i772
  %i774 = getelementptr inbounds [4 x i32], ptr %i773, i64 0, i64 1
  %i775 = load i32, ptr %i774, align 4
  %i776 = add i32 %i754, %i775
  %i777 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i778 = zext i16 %i764 to i64
  %i779 = getelementptr inbounds [258 x [4 x i32]], ptr %i777, i64 0, i64 %i778
  %i780 = getelementptr inbounds [4 x i32], ptr %i779, i64 0, i64 2
  %i781 = load i32, ptr %i780, align 8
  %i782 = add i32 %i760, %i781
  %i783 = add nsw i32 %.123, 21
  %i784 = sext i32 %i783 to i64
  %i785 = getelementptr inbounds i16, ptr %i55, i64 %i784
  %i786 = load i16, ptr %i785, align 2
  %i787 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i788 = zext i16 %i786 to i64
  %i789 = getelementptr inbounds [258 x [4 x i32]], ptr %i787, i64 0, i64 %i788
  %i790 = getelementptr inbounds [4 x i32], ptr %i789, i64 0, i64 0
  %i791 = load i32, ptr %i790, align 8
  %i792 = add i32 %i770, %i791
  %i793 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i794 = zext i16 %i786 to i64
  %i795 = getelementptr inbounds [258 x [4 x i32]], ptr %i793, i64 0, i64 %i794
  %i796 = getelementptr inbounds [4 x i32], ptr %i795, i64 0, i64 1
  %i797 = load i32, ptr %i796, align 4
  %i798 = add i32 %i776, %i797
  %i799 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i800 = zext i16 %i786 to i64
  %i801 = getelementptr inbounds [258 x [4 x i32]], ptr %i799, i64 0, i64 %i800
  %i802 = getelementptr inbounds [4 x i32], ptr %i801, i64 0, i64 2
  %i803 = load i32, ptr %i802, align 8
  %i804 = add i32 %i782, %i803
  %i805 = add nsw i32 %.123, 22
  %i806 = sext i32 %i805 to i64
  %i807 = getelementptr inbounds i16, ptr %i55, i64 %i806
  %i808 = load i16, ptr %i807, align 2
  %i809 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i810 = zext i16 %i808 to i64
  %i811 = getelementptr inbounds [258 x [4 x i32]], ptr %i809, i64 0, i64 %i810
  %i812 = getelementptr inbounds [4 x i32], ptr %i811, i64 0, i64 0
  %i813 = load i32, ptr %i812, align 8
  %i814 = add i32 %i792, %i813
  %i815 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i816 = zext i16 %i808 to i64
  %i817 = getelementptr inbounds [258 x [4 x i32]], ptr %i815, i64 0, i64 %i816
  %i818 = getelementptr inbounds [4 x i32], ptr %i817, i64 0, i64 1
  %i819 = load i32, ptr %i818, align 4
  %i820 = add i32 %i798, %i819
  %i821 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i822 = zext i16 %i808 to i64
  %i823 = getelementptr inbounds [258 x [4 x i32]], ptr %i821, i64 0, i64 %i822
  %i824 = getelementptr inbounds [4 x i32], ptr %i823, i64 0, i64 2
  %i825 = load i32, ptr %i824, align 8
  %i826 = add i32 %i804, %i825
  %i827 = add nsw i32 %.123, 23
  %i828 = sext i32 %i827 to i64
  %i829 = getelementptr inbounds i16, ptr %i55, i64 %i828
  %i830 = load i16, ptr %i829, align 2
  %i831 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i832 = zext i16 %i830 to i64
  %i833 = getelementptr inbounds [258 x [4 x i32]], ptr %i831, i64 0, i64 %i832
  %i834 = getelementptr inbounds [4 x i32], ptr %i833, i64 0, i64 0
  %i835 = load i32, ptr %i834, align 8
  %i836 = add i32 %i814, %i835
  %i837 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i838 = zext i16 %i830 to i64
  %i839 = getelementptr inbounds [258 x [4 x i32]], ptr %i837, i64 0, i64 %i838
  %i840 = getelementptr inbounds [4 x i32], ptr %i839, i64 0, i64 1
  %i841 = load i32, ptr %i840, align 4
  %i842 = add i32 %i820, %i841
  %i843 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i844 = zext i16 %i830 to i64
  %i845 = getelementptr inbounds [258 x [4 x i32]], ptr %i843, i64 0, i64 %i844
  %i846 = getelementptr inbounds [4 x i32], ptr %i845, i64 0, i64 2
  %i847 = load i32, ptr %i846, align 8
  %i848 = add i32 %i826, %i847
  %i849 = add nsw i32 %.123, 24
  %i850 = sext i32 %i849 to i64
  %i851 = getelementptr inbounds i16, ptr %i55, i64 %i850
  %i852 = load i16, ptr %i851, align 2
  %i853 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i854 = zext i16 %i852 to i64
  %i855 = getelementptr inbounds [258 x [4 x i32]], ptr %i853, i64 0, i64 %i854
  %i856 = getelementptr inbounds [4 x i32], ptr %i855, i64 0, i64 0
  %i857 = load i32, ptr %i856, align 8
  %i858 = add i32 %i836, %i857
  %i859 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i860 = zext i16 %i852 to i64
  %i861 = getelementptr inbounds [258 x [4 x i32]], ptr %i859, i64 0, i64 %i860
  %i862 = getelementptr inbounds [4 x i32], ptr %i861, i64 0, i64 1
  %i863 = load i32, ptr %i862, align 4
  %i864 = add i32 %i842, %i863
  %i865 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i866 = zext i16 %i852 to i64
  %i867 = getelementptr inbounds [258 x [4 x i32]], ptr %i865, i64 0, i64 %i866
  %i868 = getelementptr inbounds [4 x i32], ptr %i867, i64 0, i64 2
  %i869 = load i32, ptr %i868, align 8
  %i870 = add i32 %i848, %i869
  %i871 = add nsw i32 %.123, 25
  %i872 = sext i32 %i871 to i64
  %i873 = getelementptr inbounds i16, ptr %i55, i64 %i872
  %i874 = load i16, ptr %i873, align 2
  %i875 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i876 = zext i16 %i874 to i64
  %i877 = getelementptr inbounds [258 x [4 x i32]], ptr %i875, i64 0, i64 %i876
  %i878 = getelementptr inbounds [4 x i32], ptr %i877, i64 0, i64 0
  %i879 = load i32, ptr %i878, align 8
  %i880 = add i32 %i858, %i879
  %i881 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i882 = zext i16 %i874 to i64
  %i883 = getelementptr inbounds [258 x [4 x i32]], ptr %i881, i64 0, i64 %i882
  %i884 = getelementptr inbounds [4 x i32], ptr %i883, i64 0, i64 1
  %i885 = load i32, ptr %i884, align 4
  %i886 = add i32 %i864, %i885
  %i887 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i888 = zext i16 %i874 to i64
  %i889 = getelementptr inbounds [258 x [4 x i32]], ptr %i887, i64 0, i64 %i888
  %i890 = getelementptr inbounds [4 x i32], ptr %i889, i64 0, i64 2
  %i891 = load i32, ptr %i890, align 8
  %i892 = add i32 %i870, %i891
  %i893 = add nsw i32 %.123, 26
  %i894 = sext i32 %i893 to i64
  %i895 = getelementptr inbounds i16, ptr %i55, i64 %i894
  %i896 = load i16, ptr %i895, align 2
  %i897 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i898 = zext i16 %i896 to i64
  %i899 = getelementptr inbounds [258 x [4 x i32]], ptr %i897, i64 0, i64 %i898
  %i900 = getelementptr inbounds [4 x i32], ptr %i899, i64 0, i64 0
  %i901 = load i32, ptr %i900, align 8
  %i902 = add i32 %i880, %i901
  %i903 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i904 = zext i16 %i896 to i64
  %i905 = getelementptr inbounds [258 x [4 x i32]], ptr %i903, i64 0, i64 %i904
  %i906 = getelementptr inbounds [4 x i32], ptr %i905, i64 0, i64 1
  %i907 = load i32, ptr %i906, align 4
  %i908 = add i32 %i886, %i907
  %i909 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i910 = zext i16 %i896 to i64
  %i911 = getelementptr inbounds [258 x [4 x i32]], ptr %i909, i64 0, i64 %i910
  %i912 = getelementptr inbounds [4 x i32], ptr %i911, i64 0, i64 2
  %i913 = load i32, ptr %i912, align 8
  %i914 = add i32 %i892, %i913
  %i915 = add nsw i32 %.123, 27
  %i916 = sext i32 %i915 to i64
  %i917 = getelementptr inbounds i16, ptr %i55, i64 %i916
  %i918 = load i16, ptr %i917, align 2
  %i919 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i920 = zext i16 %i918 to i64
  %i921 = getelementptr inbounds [258 x [4 x i32]], ptr %i919, i64 0, i64 %i920
  %i922 = getelementptr inbounds [4 x i32], ptr %i921, i64 0, i64 0
  %i923 = load i32, ptr %i922, align 8
  %i924 = add i32 %i902, %i923
  %i925 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i926 = zext i16 %i918 to i64
  %i927 = getelementptr inbounds [258 x [4 x i32]], ptr %i925, i64 0, i64 %i926
  %i928 = getelementptr inbounds [4 x i32], ptr %i927, i64 0, i64 1
  %i929 = load i32, ptr %i928, align 4
  %i930 = add i32 %i908, %i929
  %i931 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i932 = zext i16 %i918 to i64
  %i933 = getelementptr inbounds [258 x [4 x i32]], ptr %i931, i64 0, i64 %i932
  %i934 = getelementptr inbounds [4 x i32], ptr %i933, i64 0, i64 2
  %i935 = load i32, ptr %i934, align 8
  %i936 = add i32 %i914, %i935
  %i937 = add nsw i32 %.123, 28
  %i938 = sext i32 %i937 to i64
  %i939 = getelementptr inbounds i16, ptr %i55, i64 %i938
  %i940 = load i16, ptr %i939, align 2
  %i941 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i942 = zext i16 %i940 to i64
  %i943 = getelementptr inbounds [258 x [4 x i32]], ptr %i941, i64 0, i64 %i942
  %i944 = getelementptr inbounds [4 x i32], ptr %i943, i64 0, i64 0
  %i945 = load i32, ptr %i944, align 8
  %i946 = add i32 %i924, %i945
  %i947 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i948 = zext i16 %i940 to i64
  %i949 = getelementptr inbounds [258 x [4 x i32]], ptr %i947, i64 0, i64 %i948
  %i950 = getelementptr inbounds [4 x i32], ptr %i949, i64 0, i64 1
  %i951 = load i32, ptr %i950, align 4
  %i952 = add i32 %i930, %i951
  %i953 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i954 = zext i16 %i940 to i64
  %i955 = getelementptr inbounds [258 x [4 x i32]], ptr %i953, i64 0, i64 %i954
  %i956 = getelementptr inbounds [4 x i32], ptr %i955, i64 0, i64 2
  %i957 = load i32, ptr %i956, align 8
  %i958 = add i32 %i936, %i957
  %i959 = add nsw i32 %.123, 29
  %i960 = sext i32 %i959 to i64
  %i961 = getelementptr inbounds i16, ptr %i55, i64 %i960
  %i962 = load i16, ptr %i961, align 2
  %i963 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i964 = zext i16 %i962 to i64
  %i965 = getelementptr inbounds [258 x [4 x i32]], ptr %i963, i64 0, i64 %i964
  %i966 = getelementptr inbounds [4 x i32], ptr %i965, i64 0, i64 0
  %i967 = load i32, ptr %i966, align 8
  %i968 = add i32 %i946, %i967
  %i969 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i970 = zext i16 %i962 to i64
  %i971 = getelementptr inbounds [258 x [4 x i32]], ptr %i969, i64 0, i64 %i970
  %i972 = getelementptr inbounds [4 x i32], ptr %i971, i64 0, i64 1
  %i973 = load i32, ptr %i972, align 4
  %i974 = add i32 %i952, %i973
  %i975 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i976 = zext i16 %i962 to i64
  %i977 = getelementptr inbounds [258 x [4 x i32]], ptr %i975, i64 0, i64 %i976
  %i978 = getelementptr inbounds [4 x i32], ptr %i977, i64 0, i64 2
  %i979 = load i32, ptr %i978, align 8
  %i980 = add i32 %i958, %i979
  %i981 = add nsw i32 %.123, 30
  %i982 = sext i32 %i981 to i64
  %i983 = getelementptr inbounds i16, ptr %i55, i64 %i982
  %i984 = load i16, ptr %i983, align 2
  %i985 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i986 = zext i16 %i984 to i64
  %i987 = getelementptr inbounds [258 x [4 x i32]], ptr %i985, i64 0, i64 %i986
  %i988 = getelementptr inbounds [4 x i32], ptr %i987, i64 0, i64 0
  %i989 = load i32, ptr %i988, align 8
  %i990 = add i32 %i968, %i989
  %i991 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i992 = zext i16 %i984 to i64
  %i993 = getelementptr inbounds [258 x [4 x i32]], ptr %i991, i64 0, i64 %i992
  %i994 = getelementptr inbounds [4 x i32], ptr %i993, i64 0, i64 1
  %i995 = load i32, ptr %i994, align 4
  %i996 = add i32 %i974, %i995
  %i997 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i998 = zext i16 %i984 to i64
  %i999 = getelementptr inbounds [258 x [4 x i32]], ptr %i997, i64 0, i64 %i998
  %i1000 = getelementptr inbounds [4 x i32], ptr %i999, i64 0, i64 2
  %i1001 = load i32, ptr %i1000, align 8
  %i1002 = add i32 %i980, %i1001
  %i1003 = add nsw i32 %.123, 31
  %i1004 = sext i32 %i1003 to i64
  %i1005 = getelementptr inbounds i16, ptr %i55, i64 %i1004
  %i1006 = load i16, ptr %i1005, align 2
  %i1007 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1008 = zext i16 %i1006 to i64
  %i1009 = getelementptr inbounds [258 x [4 x i32]], ptr %i1007, i64 0, i64 %i1008
  %i1010 = getelementptr inbounds [4 x i32], ptr %i1009, i64 0, i64 0
  %i1011 = load i32, ptr %i1010, align 8
  %i1012 = add i32 %i990, %i1011
  %i1013 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1014 = zext i16 %i1006 to i64
  %i1015 = getelementptr inbounds [258 x [4 x i32]], ptr %i1013, i64 0, i64 %i1014
  %i1016 = getelementptr inbounds [4 x i32], ptr %i1015, i64 0, i64 1
  %i1017 = load i32, ptr %i1016, align 4
  %i1018 = add i32 %i996, %i1017
  %i1019 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1020 = zext i16 %i1006 to i64
  %i1021 = getelementptr inbounds [258 x [4 x i32]], ptr %i1019, i64 0, i64 %i1020
  %i1022 = getelementptr inbounds [4 x i32], ptr %i1021, i64 0, i64 2
  %i1023 = load i32, ptr %i1022, align 8
  %i1024 = add i32 %i1002, %i1023
  %i1025 = add nsw i32 %.123, 32
  %i1026 = sext i32 %i1025 to i64
  %i1027 = getelementptr inbounds i16, ptr %i55, i64 %i1026
  %i1028 = load i16, ptr %i1027, align 2
  %i1029 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1030 = zext i16 %i1028 to i64
  %i1031 = getelementptr inbounds [258 x [4 x i32]], ptr %i1029, i64 0, i64 %i1030
  %i1032 = getelementptr inbounds [4 x i32], ptr %i1031, i64 0, i64 0
  %i1033 = load i32, ptr %i1032, align 8
  %i1034 = add i32 %i1012, %i1033
  %i1035 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1036 = zext i16 %i1028 to i64
  %i1037 = getelementptr inbounds [258 x [4 x i32]], ptr %i1035, i64 0, i64 %i1036
  %i1038 = getelementptr inbounds [4 x i32], ptr %i1037, i64 0, i64 1
  %i1039 = load i32, ptr %i1038, align 4
  %i1040 = add i32 %i1018, %i1039
  %i1041 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1042 = zext i16 %i1028 to i64
  %i1043 = getelementptr inbounds [258 x [4 x i32]], ptr %i1041, i64 0, i64 %i1042
  %i1044 = getelementptr inbounds [4 x i32], ptr %i1043, i64 0, i64 2
  %i1045 = load i32, ptr %i1044, align 8
  %i1046 = add i32 %i1024, %i1045
  %i1047 = add nsw i32 %.123, 33
  %i1048 = sext i32 %i1047 to i64
  %i1049 = getelementptr inbounds i16, ptr %i55, i64 %i1048
  %i1050 = load i16, ptr %i1049, align 2
  %i1051 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1052 = zext i16 %i1050 to i64
  %i1053 = getelementptr inbounds [258 x [4 x i32]], ptr %i1051, i64 0, i64 %i1052
  %i1054 = getelementptr inbounds [4 x i32], ptr %i1053, i64 0, i64 0
  %i1055 = load i32, ptr %i1054, align 8
  %i1056 = add i32 %i1034, %i1055
  %i1057 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1058 = zext i16 %i1050 to i64
  %i1059 = getelementptr inbounds [258 x [4 x i32]], ptr %i1057, i64 0, i64 %i1058
  %i1060 = getelementptr inbounds [4 x i32], ptr %i1059, i64 0, i64 1
  %i1061 = load i32, ptr %i1060, align 4
  %i1062 = add i32 %i1040, %i1061
  %i1063 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1064 = zext i16 %i1050 to i64
  %i1065 = getelementptr inbounds [258 x [4 x i32]], ptr %i1063, i64 0, i64 %i1064
  %i1066 = getelementptr inbounds [4 x i32], ptr %i1065, i64 0, i64 2
  %i1067 = load i32, ptr %i1066, align 8
  %i1068 = add i32 %i1046, %i1067
  %i1069 = add nsw i32 %.123, 34
  %i1070 = sext i32 %i1069 to i64
  %i1071 = getelementptr inbounds i16, ptr %i55, i64 %i1070
  %i1072 = load i16, ptr %i1071, align 2
  %i1073 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1074 = zext i16 %i1072 to i64
  %i1075 = getelementptr inbounds [258 x [4 x i32]], ptr %i1073, i64 0, i64 %i1074
  %i1076 = getelementptr inbounds [4 x i32], ptr %i1075, i64 0, i64 0
  %i1077 = load i32, ptr %i1076, align 8
  %i1078 = add i32 %i1056, %i1077
  %i1079 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1080 = zext i16 %i1072 to i64
  %i1081 = getelementptr inbounds [258 x [4 x i32]], ptr %i1079, i64 0, i64 %i1080
  %i1082 = getelementptr inbounds [4 x i32], ptr %i1081, i64 0, i64 1
  %i1083 = load i32, ptr %i1082, align 4
  %i1084 = add i32 %i1062, %i1083
  %i1085 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1086 = zext i16 %i1072 to i64
  %i1087 = getelementptr inbounds [258 x [4 x i32]], ptr %i1085, i64 0, i64 %i1086
  %i1088 = getelementptr inbounds [4 x i32], ptr %i1087, i64 0, i64 2
  %i1089 = load i32, ptr %i1088, align 8
  %i1090 = add i32 %i1068, %i1089
  %i1091 = add nsw i32 %.123, 35
  %i1092 = sext i32 %i1091 to i64
  %i1093 = getelementptr inbounds i16, ptr %i55, i64 %i1092
  %i1094 = load i16, ptr %i1093, align 2
  %i1095 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1096 = zext i16 %i1094 to i64
  %i1097 = getelementptr inbounds [258 x [4 x i32]], ptr %i1095, i64 0, i64 %i1096
  %i1098 = getelementptr inbounds [4 x i32], ptr %i1097, i64 0, i64 0
  %i1099 = load i32, ptr %i1098, align 8
  %i1100 = add i32 %i1078, %i1099
  %i1101 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1102 = zext i16 %i1094 to i64
  %i1103 = getelementptr inbounds [258 x [4 x i32]], ptr %i1101, i64 0, i64 %i1102
  %i1104 = getelementptr inbounds [4 x i32], ptr %i1103, i64 0, i64 1
  %i1105 = load i32, ptr %i1104, align 4
  %i1106 = add i32 %i1084, %i1105
  %i1107 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1108 = zext i16 %i1094 to i64
  %i1109 = getelementptr inbounds [258 x [4 x i32]], ptr %i1107, i64 0, i64 %i1108
  %i1110 = getelementptr inbounds [4 x i32], ptr %i1109, i64 0, i64 2
  %i1111 = load i32, ptr %i1110, align 8
  %i1112 = add i32 %i1090, %i1111
  %i1113 = add nsw i32 %.123, 36
  %i1114 = sext i32 %i1113 to i64
  %i1115 = getelementptr inbounds i16, ptr %i55, i64 %i1114
  %i1116 = load i16, ptr %i1115, align 2
  %i1117 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1118 = zext i16 %i1116 to i64
  %i1119 = getelementptr inbounds [258 x [4 x i32]], ptr %i1117, i64 0, i64 %i1118
  %i1120 = getelementptr inbounds [4 x i32], ptr %i1119, i64 0, i64 0
  %i1121 = load i32, ptr %i1120, align 8
  %i1122 = add i32 %i1100, %i1121
  %i1123 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1124 = zext i16 %i1116 to i64
  %i1125 = getelementptr inbounds [258 x [4 x i32]], ptr %i1123, i64 0, i64 %i1124
  %i1126 = getelementptr inbounds [4 x i32], ptr %i1125, i64 0, i64 1
  %i1127 = load i32, ptr %i1126, align 4
  %i1128 = add i32 %i1106, %i1127
  %i1129 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1130 = zext i16 %i1116 to i64
  %i1131 = getelementptr inbounds [258 x [4 x i32]], ptr %i1129, i64 0, i64 %i1130
  %i1132 = getelementptr inbounds [4 x i32], ptr %i1131, i64 0, i64 2
  %i1133 = load i32, ptr %i1132, align 8
  %i1134 = add i32 %i1112, %i1133
  %i1135 = add nsw i32 %.123, 37
  %i1136 = sext i32 %i1135 to i64
  %i1137 = getelementptr inbounds i16, ptr %i55, i64 %i1136
  %i1138 = load i16, ptr %i1137, align 2
  %i1139 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1140 = zext i16 %i1138 to i64
  %i1141 = getelementptr inbounds [258 x [4 x i32]], ptr %i1139, i64 0, i64 %i1140
  %i1142 = getelementptr inbounds [4 x i32], ptr %i1141, i64 0, i64 0
  %i1143 = load i32, ptr %i1142, align 8
  %i1144 = add i32 %i1122, %i1143
  %i1145 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1146 = zext i16 %i1138 to i64
  %i1147 = getelementptr inbounds [258 x [4 x i32]], ptr %i1145, i64 0, i64 %i1146
  %i1148 = getelementptr inbounds [4 x i32], ptr %i1147, i64 0, i64 1
  %i1149 = load i32, ptr %i1148, align 4
  %i1150 = add i32 %i1128, %i1149
  %i1151 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1152 = zext i16 %i1138 to i64
  %i1153 = getelementptr inbounds [258 x [4 x i32]], ptr %i1151, i64 0, i64 %i1152
  %i1154 = getelementptr inbounds [4 x i32], ptr %i1153, i64 0, i64 2
  %i1155 = load i32, ptr %i1154, align 8
  %i1156 = add i32 %i1134, %i1155
  %i1157 = add nsw i32 %.123, 38
  %i1158 = sext i32 %i1157 to i64
  %i1159 = getelementptr inbounds i16, ptr %i55, i64 %i1158
  %i1160 = load i16, ptr %i1159, align 2
  %i1161 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1162 = zext i16 %i1160 to i64
  %i1163 = getelementptr inbounds [258 x [4 x i32]], ptr %i1161, i64 0, i64 %i1162
  %i1164 = getelementptr inbounds [4 x i32], ptr %i1163, i64 0, i64 0
  %i1165 = load i32, ptr %i1164, align 8
  %i1166 = add i32 %i1144, %i1165
  %i1167 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1168 = zext i16 %i1160 to i64
  %i1169 = getelementptr inbounds [258 x [4 x i32]], ptr %i1167, i64 0, i64 %i1168
  %i1170 = getelementptr inbounds [4 x i32], ptr %i1169, i64 0, i64 1
  %i1171 = load i32, ptr %i1170, align 4
  %i1172 = add i32 %i1150, %i1171
  %i1173 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1174 = zext i16 %i1160 to i64
  %i1175 = getelementptr inbounds [258 x [4 x i32]], ptr %i1173, i64 0, i64 %i1174
  %i1176 = getelementptr inbounds [4 x i32], ptr %i1175, i64 0, i64 2
  %i1177 = load i32, ptr %i1176, align 8
  %i1178 = add i32 %i1156, %i1177
  %i1179 = add nsw i32 %.123, 39
  %i1180 = sext i32 %i1179 to i64
  %i1181 = getelementptr inbounds i16, ptr %i55, i64 %i1180
  %i1182 = load i16, ptr %i1181, align 2
  %i1183 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1184 = zext i16 %i1182 to i64
  %i1185 = getelementptr inbounds [258 x [4 x i32]], ptr %i1183, i64 0, i64 %i1184
  %i1186 = getelementptr inbounds [4 x i32], ptr %i1185, i64 0, i64 0
  %i1187 = load i32, ptr %i1186, align 8
  %i1188 = add i32 %i1166, %i1187
  %i1189 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1190 = zext i16 %i1182 to i64
  %i1191 = getelementptr inbounds [258 x [4 x i32]], ptr %i1189, i64 0, i64 %i1190
  %i1192 = getelementptr inbounds [4 x i32], ptr %i1191, i64 0, i64 1
  %i1193 = load i32, ptr %i1192, align 4
  %i1194 = add i32 %i1172, %i1193
  %i1195 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1196 = zext i16 %i1182 to i64
  %i1197 = getelementptr inbounds [258 x [4 x i32]], ptr %i1195, i64 0, i64 %i1196
  %i1198 = getelementptr inbounds [4 x i32], ptr %i1197, i64 0, i64 2
  %i1199 = load i32, ptr %i1198, align 8
  %i1200 = add i32 %i1178, %i1199
  %i1201 = add nsw i32 %.123, 40
  %i1202 = sext i32 %i1201 to i64
  %i1203 = getelementptr inbounds i16, ptr %i55, i64 %i1202
  %i1204 = load i16, ptr %i1203, align 2
  %i1205 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1206 = zext i16 %i1204 to i64
  %i1207 = getelementptr inbounds [258 x [4 x i32]], ptr %i1205, i64 0, i64 %i1206
  %i1208 = getelementptr inbounds [4 x i32], ptr %i1207, i64 0, i64 0
  %i1209 = load i32, ptr %i1208, align 8
  %i1210 = add i32 %i1188, %i1209
  %i1211 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1212 = zext i16 %i1204 to i64
  %i1213 = getelementptr inbounds [258 x [4 x i32]], ptr %i1211, i64 0, i64 %i1212
  %i1214 = getelementptr inbounds [4 x i32], ptr %i1213, i64 0, i64 1
  %i1215 = load i32, ptr %i1214, align 4
  %i1216 = add i32 %i1194, %i1215
  %i1217 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1218 = zext i16 %i1204 to i64
  %i1219 = getelementptr inbounds [258 x [4 x i32]], ptr %i1217, i64 0, i64 %i1218
  %i1220 = getelementptr inbounds [4 x i32], ptr %i1219, i64 0, i64 2
  %i1221 = load i32, ptr %i1220, align 8
  %i1222 = add i32 %i1200, %i1221
  %i1223 = add nsw i32 %.123, 41
  %i1224 = sext i32 %i1223 to i64
  %i1225 = getelementptr inbounds i16, ptr %i55, i64 %i1224
  %i1226 = load i16, ptr %i1225, align 2
  %i1227 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1228 = zext i16 %i1226 to i64
  %i1229 = getelementptr inbounds [258 x [4 x i32]], ptr %i1227, i64 0, i64 %i1228
  %i1230 = getelementptr inbounds [4 x i32], ptr %i1229, i64 0, i64 0
  %i1231 = load i32, ptr %i1230, align 8
  %i1232 = add i32 %i1210, %i1231
  %i1233 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1234 = zext i16 %i1226 to i64
  %i1235 = getelementptr inbounds [258 x [4 x i32]], ptr %i1233, i64 0, i64 %i1234
  %i1236 = getelementptr inbounds [4 x i32], ptr %i1235, i64 0, i64 1
  %i1237 = load i32, ptr %i1236, align 4
  %i1238 = add i32 %i1216, %i1237
  %i1239 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1240 = zext i16 %i1226 to i64
  %i1241 = getelementptr inbounds [258 x [4 x i32]], ptr %i1239, i64 0, i64 %i1240
  %i1242 = getelementptr inbounds [4 x i32], ptr %i1241, i64 0, i64 2
  %i1243 = load i32, ptr %i1242, align 8
  %i1244 = add i32 %i1222, %i1243
  %i1245 = add nsw i32 %.123, 42
  %i1246 = sext i32 %i1245 to i64
  %i1247 = getelementptr inbounds i16, ptr %i55, i64 %i1246
  %i1248 = load i16, ptr %i1247, align 2
  %i1249 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1250 = zext i16 %i1248 to i64
  %i1251 = getelementptr inbounds [258 x [4 x i32]], ptr %i1249, i64 0, i64 %i1250
  %i1252 = getelementptr inbounds [4 x i32], ptr %i1251, i64 0, i64 0
  %i1253 = load i32, ptr %i1252, align 8
  %i1254 = add i32 %i1232, %i1253
  %i1255 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1256 = zext i16 %i1248 to i64
  %i1257 = getelementptr inbounds [258 x [4 x i32]], ptr %i1255, i64 0, i64 %i1256
  %i1258 = getelementptr inbounds [4 x i32], ptr %i1257, i64 0, i64 1
  %i1259 = load i32, ptr %i1258, align 4
  %i1260 = add i32 %i1238, %i1259
  %i1261 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1262 = zext i16 %i1248 to i64
  %i1263 = getelementptr inbounds [258 x [4 x i32]], ptr %i1261, i64 0, i64 %i1262
  %i1264 = getelementptr inbounds [4 x i32], ptr %i1263, i64 0, i64 2
  %i1265 = load i32, ptr %i1264, align 8
  %i1266 = add i32 %i1244, %i1265
  %i1267 = add nsw i32 %.123, 43
  %i1268 = sext i32 %i1267 to i64
  %i1269 = getelementptr inbounds i16, ptr %i55, i64 %i1268
  %i1270 = load i16, ptr %i1269, align 2
  %i1271 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1272 = zext i16 %i1270 to i64
  %i1273 = getelementptr inbounds [258 x [4 x i32]], ptr %i1271, i64 0, i64 %i1272
  %i1274 = getelementptr inbounds [4 x i32], ptr %i1273, i64 0, i64 0
  %i1275 = load i32, ptr %i1274, align 8
  %i1276 = add i32 %i1254, %i1275
  %i1277 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1278 = zext i16 %i1270 to i64
  %i1279 = getelementptr inbounds [258 x [4 x i32]], ptr %i1277, i64 0, i64 %i1278
  %i1280 = getelementptr inbounds [4 x i32], ptr %i1279, i64 0, i64 1
  %i1281 = load i32, ptr %i1280, align 4
  %i1282 = add i32 %i1260, %i1281
  %i1283 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1284 = zext i16 %i1270 to i64
  %i1285 = getelementptr inbounds [258 x [4 x i32]], ptr %i1283, i64 0, i64 %i1284
  %i1286 = getelementptr inbounds [4 x i32], ptr %i1285, i64 0, i64 2
  %i1287 = load i32, ptr %i1286, align 8
  %i1288 = add i32 %i1266, %i1287
  %i1289 = add nsw i32 %.123, 44
  %i1290 = sext i32 %i1289 to i64
  %i1291 = getelementptr inbounds i16, ptr %i55, i64 %i1290
  %i1292 = load i16, ptr %i1291, align 2
  %i1293 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1294 = zext i16 %i1292 to i64
  %i1295 = getelementptr inbounds [258 x [4 x i32]], ptr %i1293, i64 0, i64 %i1294
  %i1296 = getelementptr inbounds [4 x i32], ptr %i1295, i64 0, i64 0
  %i1297 = load i32, ptr %i1296, align 8
  %i1298 = add i32 %i1276, %i1297
  %i1299 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1300 = zext i16 %i1292 to i64
  %i1301 = getelementptr inbounds [258 x [4 x i32]], ptr %i1299, i64 0, i64 %i1300
  %i1302 = getelementptr inbounds [4 x i32], ptr %i1301, i64 0, i64 1
  %i1303 = load i32, ptr %i1302, align 4
  %i1304 = add i32 %i1282, %i1303
  %i1305 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1306 = zext i16 %i1292 to i64
  %i1307 = getelementptr inbounds [258 x [4 x i32]], ptr %i1305, i64 0, i64 %i1306
  %i1308 = getelementptr inbounds [4 x i32], ptr %i1307, i64 0, i64 2
  %i1309 = load i32, ptr %i1308, align 8
  %i1310 = add i32 %i1288, %i1309
  %i1311 = add nsw i32 %.123, 45
  %i1312 = sext i32 %i1311 to i64
  %i1313 = getelementptr inbounds i16, ptr %i55, i64 %i1312
  %i1314 = load i16, ptr %i1313, align 2
  %i1315 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1316 = zext i16 %i1314 to i64
  %i1317 = getelementptr inbounds [258 x [4 x i32]], ptr %i1315, i64 0, i64 %i1316
  %i1318 = getelementptr inbounds [4 x i32], ptr %i1317, i64 0, i64 0
  %i1319 = load i32, ptr %i1318, align 8
  %i1320 = add i32 %i1298, %i1319
  %i1321 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1322 = zext i16 %i1314 to i64
  %i1323 = getelementptr inbounds [258 x [4 x i32]], ptr %i1321, i64 0, i64 %i1322
  %i1324 = getelementptr inbounds [4 x i32], ptr %i1323, i64 0, i64 1
  %i1325 = load i32, ptr %i1324, align 4
  %i1326 = add i32 %i1304, %i1325
  %i1327 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1328 = zext i16 %i1314 to i64
  %i1329 = getelementptr inbounds [258 x [4 x i32]], ptr %i1327, i64 0, i64 %i1328
  %i1330 = getelementptr inbounds [4 x i32], ptr %i1329, i64 0, i64 2
  %i1331 = load i32, ptr %i1330, align 8
  %i1332 = add i32 %i1310, %i1331
  %i1333 = add nsw i32 %.123, 46
  %i1334 = sext i32 %i1333 to i64
  %i1335 = getelementptr inbounds i16, ptr %i55, i64 %i1334
  %i1336 = load i16, ptr %i1335, align 2
  %i1337 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1338 = zext i16 %i1336 to i64
  %i1339 = getelementptr inbounds [258 x [4 x i32]], ptr %i1337, i64 0, i64 %i1338
  %i1340 = getelementptr inbounds [4 x i32], ptr %i1339, i64 0, i64 0
  %i1341 = load i32, ptr %i1340, align 8
  %i1342 = add i32 %i1320, %i1341
  %i1343 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1344 = zext i16 %i1336 to i64
  %i1345 = getelementptr inbounds [258 x [4 x i32]], ptr %i1343, i64 0, i64 %i1344
  %i1346 = getelementptr inbounds [4 x i32], ptr %i1345, i64 0, i64 1
  %i1347 = load i32, ptr %i1346, align 4
  %i1348 = add i32 %i1326, %i1347
  %i1349 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1350 = zext i16 %i1336 to i64
  %i1351 = getelementptr inbounds [258 x [4 x i32]], ptr %i1349, i64 0, i64 %i1350
  %i1352 = getelementptr inbounds [4 x i32], ptr %i1351, i64 0, i64 2
  %i1353 = load i32, ptr %i1352, align 8
  %i1354 = add i32 %i1332, %i1353
  %i1355 = add nsw i32 %.123, 47
  %i1356 = sext i32 %i1355 to i64
  %i1357 = getelementptr inbounds i16, ptr %i55, i64 %i1356
  %i1358 = load i16, ptr %i1357, align 2
  %i1359 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1360 = zext i16 %i1358 to i64
  %i1361 = getelementptr inbounds [258 x [4 x i32]], ptr %i1359, i64 0, i64 %i1360
  %i1362 = getelementptr inbounds [4 x i32], ptr %i1361, i64 0, i64 0
  %i1363 = load i32, ptr %i1362, align 8
  %i1364 = add i32 %i1342, %i1363
  %i1365 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1366 = zext i16 %i1358 to i64
  %i1367 = getelementptr inbounds [258 x [4 x i32]], ptr %i1365, i64 0, i64 %i1366
  %i1368 = getelementptr inbounds [4 x i32], ptr %i1367, i64 0, i64 1
  %i1369 = load i32, ptr %i1368, align 4
  %i1370 = add i32 %i1348, %i1369
  %i1371 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1372 = zext i16 %i1358 to i64
  %i1373 = getelementptr inbounds [258 x [4 x i32]], ptr %i1371, i64 0, i64 %i1372
  %i1374 = getelementptr inbounds [4 x i32], ptr %i1373, i64 0, i64 2
  %i1375 = load i32, ptr %i1374, align 8
  %i1376 = add i32 %i1354, %i1375
  %i1377 = add nsw i32 %.123, 48
  %i1378 = sext i32 %i1377 to i64
  %i1379 = getelementptr inbounds i16, ptr %i55, i64 %i1378
  %i1380 = load i16, ptr %i1379, align 2
  %i1381 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1382 = zext i16 %i1380 to i64
  %i1383 = getelementptr inbounds [258 x [4 x i32]], ptr %i1381, i64 0, i64 %i1382
  %i1384 = getelementptr inbounds [4 x i32], ptr %i1383, i64 0, i64 0
  %i1385 = load i32, ptr %i1384, align 8
  %i1386 = add i32 %i1364, %i1385
  %i1387 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1388 = zext i16 %i1380 to i64
  %i1389 = getelementptr inbounds [258 x [4 x i32]], ptr %i1387, i64 0, i64 %i1388
  %i1390 = getelementptr inbounds [4 x i32], ptr %i1389, i64 0, i64 1
  %i1391 = load i32, ptr %i1390, align 4
  %i1392 = add i32 %i1370, %i1391
  %i1393 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1394 = zext i16 %i1380 to i64
  %i1395 = getelementptr inbounds [258 x [4 x i32]], ptr %i1393, i64 0, i64 %i1394
  %i1396 = getelementptr inbounds [4 x i32], ptr %i1395, i64 0, i64 2
  %i1397 = load i32, ptr %i1396, align 8
  %i1398 = add i32 %i1376, %i1397
  %i1399 = add nsw i32 %.123, 49
  %i1400 = sext i32 %i1399 to i64
  %i1401 = getelementptr inbounds i16, ptr %i55, i64 %i1400
  %i1402 = load i16, ptr %i1401, align 2
  %i1403 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1404 = zext i16 %i1402 to i64
  %i1405 = getelementptr inbounds [258 x [4 x i32]], ptr %i1403, i64 0, i64 %i1404
  %i1406 = getelementptr inbounds [4 x i32], ptr %i1405, i64 0, i64 0
  %i1407 = load i32, ptr %i1406, align 8
  %i1408 = add i32 %i1386, %i1407
  %i1409 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1410 = zext i16 %i1402 to i64
  %i1411 = getelementptr inbounds [258 x [4 x i32]], ptr %i1409, i64 0, i64 %i1410
  %i1412 = getelementptr inbounds [4 x i32], ptr %i1411, i64 0, i64 1
  %i1413 = load i32, ptr %i1412, align 4
  %i1414 = add i32 %i1392, %i1413
  %i1415 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 38
  %i1416 = zext i16 %i1402 to i64
  %i1417 = getelementptr inbounds [258 x [4 x i32]], ptr %i1415, i64 0, i64 %i1416
  %i1418 = getelementptr inbounds [4 x i32], ptr %i1417, i64 0, i64 2
  %i1419 = load i32, ptr %i1418, align 8
  %i1420 = add i32 %i1398, %i1419
  %i1421 = and i32 %i1408, 65535
  %i1422 = trunc i32 %i1421 to i16
  %i1423 = getelementptr inbounds [6 x i16], ptr %i, i64 0, i64 0
  store i16 %i1422, ptr %i1423, align 2
  %i1424 = lshr i32 %i1408, 16
  %i1425 = trunc i32 %i1424 to i16
  %i1426 = getelementptr inbounds [6 x i16], ptr %i, i64 0, i64 1
  store i16 %i1425, ptr %i1426, align 2
  %i1427 = and i32 %i1414, 65535
  %i1428 = trunc i32 %i1427 to i16
  %i1429 = getelementptr inbounds [6 x i16], ptr %i, i64 0, i64 2
  store i16 %i1428, ptr %i1429, align 2
  %i1430 = lshr i32 %i1414, 16
  %i1431 = trunc i32 %i1430 to i16
  %i1432 = getelementptr inbounds [6 x i16], ptr %i, i64 0, i64 3
  store i16 %i1431, ptr %i1432, align 2
  %i1433 = and i32 %i1420, 65535
  %i1434 = trunc i32 %i1433 to i16
  %i1435 = getelementptr inbounds [6 x i16], ptr %i, i64 0, i64 4
  store i16 %i1434, ptr %i1435, align 2
  %i1436 = lshr i32 %i1420, 16
  %i1437 = trunc i32 %i1436 to i16
  %i1438 = getelementptr inbounds [6 x i16], ptr %i, i64 0, i64 5
  store i16 %i1437, ptr %i1438, align 2
  br label %bb1468

bb1439:                                           ; preds = %bb316, %bb314
  br label %bb1440

bb1440:                                           ; preds = %bb1465, %bb1439
  %.08 = phi i32 [ %.123, %bb1439 ], [ %i1466, %bb1465 ]
  %i1441 = icmp sle i32 %.08, %.227
  br i1 %i1441, label %bb1442, label %bb1468

bb1442:                                           ; preds = %bb1440
  %i1443 = sext i32 %.08 to i64
  %i1444 = getelementptr inbounds i16, ptr %i55, i64 %i1443
  %i1445 = load i16, ptr %i1444, align 2
  br label %bb1446

bb1446:                                           ; preds = %bb1448, %bb1442
  %.4 = phi i32 [ 0, %bb1442 ], [ %i1463, %bb1448 ]
  %i1447 = icmp slt i32 %.4, %.346
  br i1 %i1447, label %bb1448, label %bb1465

bb1448:                                           ; preds = %bb1446
  %i1449 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i1450 = sext i32 %.4 to i64
  %i1451 = getelementptr inbounds [6 x [258 x i8]], ptr %i1449, i64 0, i64 %i1450
  %i1452 = zext i16 %i1445 to i64
  %i1453 = getelementptr inbounds [258 x i8], ptr %i1451, i64 0, i64 %i1452
  %i1454 = load i8, ptr %i1453, align 1
  %i1455 = zext i8 %i1454 to i32
  %i1456 = sext i32 %.4 to i64
  %i1457 = getelementptr inbounds [6 x i16], ptr %i, i64 0, i64 %i1456
  %i1458 = load i16, ptr %i1457, align 2
  %i1459 = zext i16 %i1458 to i32
  %i1460 = add nsw i32 %i1459, %i1455
  %i1461 = trunc i32 %i1460 to i16
  store i16 %i1461, ptr %i1457, align 2
  %i1463 = add nsw i32 %.4, 1
  br label %bb1446, !llvm.loop !22

bb1465:                                           ; preds = %bb1446
  %i1466 = add nsw i32 %.08, 1
  br label %bb1440, !llvm.loop !23

bb1468:                                           ; preds = %bb1440, %bb320
  br label %bb1469

bb1469:                                           ; preds = %bb1483, %bb1468
  %.032 = phi i32 [ 999999999, %bb1468 ], [ %.133, %bb1483 ]
  %.030 = phi i32 [ -1, %bb1468 ], [ %.131, %bb1483 ]
  %.5 = phi i32 [ 0, %bb1468 ], [ %i1484, %bb1483 ]
  %i1470 = icmp slt i32 %.5, %.346
  br i1 %i1470, label %bb1471, label %bb1485

bb1471:                                           ; preds = %bb1469
  %i1472 = sext i32 %.5 to i64
  %i1473 = getelementptr inbounds [6 x i16], ptr %i, i64 0, i64 %i1472
  %i1474 = load i16, ptr %i1473, align 2
  %i1475 = zext i16 %i1474 to i32
  %i1476 = icmp slt i32 %i1475, %.032
  br i1 %i1476, label %bb1477, label %bb1483

bb1477:                                           ; preds = %bb1471
  %i1478 = sext i32 %.5 to i64
  %i1479 = getelementptr inbounds [6 x i16], ptr %i, i64 0, i64 %i1478
  %i1480 = load i16, ptr %i1479, align 2
  %i1481 = zext i16 %i1480 to i32
  br label %bb1483

bb1483:                                           ; preds = %bb1471, %bb1477
  %.133 = phi i32 [ %i1481, %bb1477 ], [ %.032, %bb1471 ]
  %.131 = phi i32 [ %.5, %bb1477 ], [ %.030, %bb1471 ]
  %i1484 = add nsw i32 %.5, 1
  br label %bb1469, !llvm.loop !24

bb1485:                                           ; preds = %bb1469
  %i1486 = add nsw i32 %.029, %.032
  %i1487 = sext i32 %.030 to i64
  %i1488 = getelementptr inbounds [6 x i32], ptr %i51, i64 0, i64 %i1487
  %i1489 = load i32, ptr %i1488, align 4
  %i1490 = add nsw i32 %i1489, 1
  store i32 %i1490, ptr %i1488, align 4
  %i1491 = trunc i32 %.030 to i8
  %i1492 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 33
  %i1493 = sext i32 %.136 to i64
  %i1494 = getelementptr inbounds [18002 x i8], ptr %i1492, i64 0, i64 %i1493
  store i8 %i1491, ptr %i1494, align 1
  %i1495 = add nsw i32 %.136, 1
  %i1496 = icmp eq i32 %.346, 6
  br i1 %i1496, label %bb1497, label %bb2052

bb1497:                                           ; preds = %bb1485
  %i1498 = sub nsw i32 %.227, %.123
  %i1499 = add nsw i32 %i1498, 1
  %i1500 = icmp eq i32 50, %i1499
  br i1 %i1500, label %bb1501, label %bb2052

bb1501:                                           ; preds = %bb1497
  %i1502 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1503 = sext i32 %.030 to i64
  %i1504 = getelementptr inbounds [6 x [258 x i32]], ptr %i1502, i64 0, i64 %i1503
  %i1505 = add nsw i32 %.123, 0
  %i1506 = sext i32 %i1505 to i64
  %i1507 = getelementptr inbounds i16, ptr %i55, i64 %i1506
  %i1508 = load i16, ptr %i1507, align 2
  %i1509 = zext i16 %i1508 to i64
  %i1510 = getelementptr inbounds [258 x i32], ptr %i1504, i64 0, i64 %i1509
  %i1511 = load i32, ptr %i1510, align 4
  %i1512 = add nsw i32 %i1511, 1
  store i32 %i1512, ptr %i1510, align 4
  %i1513 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1514 = sext i32 %.030 to i64
  %i1515 = getelementptr inbounds [6 x [258 x i32]], ptr %i1513, i64 0, i64 %i1514
  %i1516 = add nsw i32 %.123, 1
  %i1517 = sext i32 %i1516 to i64
  %i1518 = getelementptr inbounds i16, ptr %i55, i64 %i1517
  %i1519 = load i16, ptr %i1518, align 2
  %i1520 = zext i16 %i1519 to i64
  %i1521 = getelementptr inbounds [258 x i32], ptr %i1515, i64 0, i64 %i1520
  %i1522 = load i32, ptr %i1521, align 4
  %i1523 = add nsw i32 %i1522, 1
  store i32 %i1523, ptr %i1521, align 4
  %i1524 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1525 = sext i32 %.030 to i64
  %i1526 = getelementptr inbounds [6 x [258 x i32]], ptr %i1524, i64 0, i64 %i1525
  %i1527 = add nsw i32 %.123, 2
  %i1528 = sext i32 %i1527 to i64
  %i1529 = getelementptr inbounds i16, ptr %i55, i64 %i1528
  %i1530 = load i16, ptr %i1529, align 2
  %i1531 = zext i16 %i1530 to i64
  %i1532 = getelementptr inbounds [258 x i32], ptr %i1526, i64 0, i64 %i1531
  %i1533 = load i32, ptr %i1532, align 4
  %i1534 = add nsw i32 %i1533, 1
  store i32 %i1534, ptr %i1532, align 4
  %i1535 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1536 = sext i32 %.030 to i64
  %i1537 = getelementptr inbounds [6 x [258 x i32]], ptr %i1535, i64 0, i64 %i1536
  %i1538 = add nsw i32 %.123, 3
  %i1539 = sext i32 %i1538 to i64
  %i1540 = getelementptr inbounds i16, ptr %i55, i64 %i1539
  %i1541 = load i16, ptr %i1540, align 2
  %i1542 = zext i16 %i1541 to i64
  %i1543 = getelementptr inbounds [258 x i32], ptr %i1537, i64 0, i64 %i1542
  %i1544 = load i32, ptr %i1543, align 4
  %i1545 = add nsw i32 %i1544, 1
  store i32 %i1545, ptr %i1543, align 4
  %i1546 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1547 = sext i32 %.030 to i64
  %i1548 = getelementptr inbounds [6 x [258 x i32]], ptr %i1546, i64 0, i64 %i1547
  %i1549 = add nsw i32 %.123, 4
  %i1550 = sext i32 %i1549 to i64
  %i1551 = getelementptr inbounds i16, ptr %i55, i64 %i1550
  %i1552 = load i16, ptr %i1551, align 2
  %i1553 = zext i16 %i1552 to i64
  %i1554 = getelementptr inbounds [258 x i32], ptr %i1548, i64 0, i64 %i1553
  %i1555 = load i32, ptr %i1554, align 4
  %i1556 = add nsw i32 %i1555, 1
  store i32 %i1556, ptr %i1554, align 4
  %i1557 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1558 = sext i32 %.030 to i64
  %i1559 = getelementptr inbounds [6 x [258 x i32]], ptr %i1557, i64 0, i64 %i1558
  %i1560 = add nsw i32 %.123, 5
  %i1561 = sext i32 %i1560 to i64
  %i1562 = getelementptr inbounds i16, ptr %i55, i64 %i1561
  %i1563 = load i16, ptr %i1562, align 2
  %i1564 = zext i16 %i1563 to i64
  %i1565 = getelementptr inbounds [258 x i32], ptr %i1559, i64 0, i64 %i1564
  %i1566 = load i32, ptr %i1565, align 4
  %i1567 = add nsw i32 %i1566, 1
  store i32 %i1567, ptr %i1565, align 4
  %i1568 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1569 = sext i32 %.030 to i64
  %i1570 = getelementptr inbounds [6 x [258 x i32]], ptr %i1568, i64 0, i64 %i1569
  %i1571 = add nsw i32 %.123, 6
  %i1572 = sext i32 %i1571 to i64
  %i1573 = getelementptr inbounds i16, ptr %i55, i64 %i1572
  %i1574 = load i16, ptr %i1573, align 2
  %i1575 = zext i16 %i1574 to i64
  %i1576 = getelementptr inbounds [258 x i32], ptr %i1570, i64 0, i64 %i1575
  %i1577 = load i32, ptr %i1576, align 4
  %i1578 = add nsw i32 %i1577, 1
  store i32 %i1578, ptr %i1576, align 4
  %i1579 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1580 = sext i32 %.030 to i64
  %i1581 = getelementptr inbounds [6 x [258 x i32]], ptr %i1579, i64 0, i64 %i1580
  %i1582 = add nsw i32 %.123, 7
  %i1583 = sext i32 %i1582 to i64
  %i1584 = getelementptr inbounds i16, ptr %i55, i64 %i1583
  %i1585 = load i16, ptr %i1584, align 2
  %i1586 = zext i16 %i1585 to i64
  %i1587 = getelementptr inbounds [258 x i32], ptr %i1581, i64 0, i64 %i1586
  %i1588 = load i32, ptr %i1587, align 4
  %i1589 = add nsw i32 %i1588, 1
  store i32 %i1589, ptr %i1587, align 4
  %i1590 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1591 = sext i32 %.030 to i64
  %i1592 = getelementptr inbounds [6 x [258 x i32]], ptr %i1590, i64 0, i64 %i1591
  %i1593 = add nsw i32 %.123, 8
  %i1594 = sext i32 %i1593 to i64
  %i1595 = getelementptr inbounds i16, ptr %i55, i64 %i1594
  %i1596 = load i16, ptr %i1595, align 2
  %i1597 = zext i16 %i1596 to i64
  %i1598 = getelementptr inbounds [258 x i32], ptr %i1592, i64 0, i64 %i1597
  %i1599 = load i32, ptr %i1598, align 4
  %i1600 = add nsw i32 %i1599, 1
  store i32 %i1600, ptr %i1598, align 4
  %i1601 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1602 = sext i32 %.030 to i64
  %i1603 = getelementptr inbounds [6 x [258 x i32]], ptr %i1601, i64 0, i64 %i1602
  %i1604 = add nsw i32 %.123, 9
  %i1605 = sext i32 %i1604 to i64
  %i1606 = getelementptr inbounds i16, ptr %i55, i64 %i1605
  %i1607 = load i16, ptr %i1606, align 2
  %i1608 = zext i16 %i1607 to i64
  %i1609 = getelementptr inbounds [258 x i32], ptr %i1603, i64 0, i64 %i1608
  %i1610 = load i32, ptr %i1609, align 4
  %i1611 = add nsw i32 %i1610, 1
  store i32 %i1611, ptr %i1609, align 4
  %i1612 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1613 = sext i32 %.030 to i64
  %i1614 = getelementptr inbounds [6 x [258 x i32]], ptr %i1612, i64 0, i64 %i1613
  %i1615 = add nsw i32 %.123, 10
  %i1616 = sext i32 %i1615 to i64
  %i1617 = getelementptr inbounds i16, ptr %i55, i64 %i1616
  %i1618 = load i16, ptr %i1617, align 2
  %i1619 = zext i16 %i1618 to i64
  %i1620 = getelementptr inbounds [258 x i32], ptr %i1614, i64 0, i64 %i1619
  %i1621 = load i32, ptr %i1620, align 4
  %i1622 = add nsw i32 %i1621, 1
  store i32 %i1622, ptr %i1620, align 4
  %i1623 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1624 = sext i32 %.030 to i64
  %i1625 = getelementptr inbounds [6 x [258 x i32]], ptr %i1623, i64 0, i64 %i1624
  %i1626 = add nsw i32 %.123, 11
  %i1627 = sext i32 %i1626 to i64
  %i1628 = getelementptr inbounds i16, ptr %i55, i64 %i1627
  %i1629 = load i16, ptr %i1628, align 2
  %i1630 = zext i16 %i1629 to i64
  %i1631 = getelementptr inbounds [258 x i32], ptr %i1625, i64 0, i64 %i1630
  %i1632 = load i32, ptr %i1631, align 4
  %i1633 = add nsw i32 %i1632, 1
  store i32 %i1633, ptr %i1631, align 4
  %i1634 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1635 = sext i32 %.030 to i64
  %i1636 = getelementptr inbounds [6 x [258 x i32]], ptr %i1634, i64 0, i64 %i1635
  %i1637 = add nsw i32 %.123, 12
  %i1638 = sext i32 %i1637 to i64
  %i1639 = getelementptr inbounds i16, ptr %i55, i64 %i1638
  %i1640 = load i16, ptr %i1639, align 2
  %i1641 = zext i16 %i1640 to i64
  %i1642 = getelementptr inbounds [258 x i32], ptr %i1636, i64 0, i64 %i1641
  %i1643 = load i32, ptr %i1642, align 4
  %i1644 = add nsw i32 %i1643, 1
  store i32 %i1644, ptr %i1642, align 4
  %i1645 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1646 = sext i32 %.030 to i64
  %i1647 = getelementptr inbounds [6 x [258 x i32]], ptr %i1645, i64 0, i64 %i1646
  %i1648 = add nsw i32 %.123, 13
  %i1649 = sext i32 %i1648 to i64
  %i1650 = getelementptr inbounds i16, ptr %i55, i64 %i1649
  %i1651 = load i16, ptr %i1650, align 2
  %i1652 = zext i16 %i1651 to i64
  %i1653 = getelementptr inbounds [258 x i32], ptr %i1647, i64 0, i64 %i1652
  %i1654 = load i32, ptr %i1653, align 4
  %i1655 = add nsw i32 %i1654, 1
  store i32 %i1655, ptr %i1653, align 4
  %i1656 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1657 = sext i32 %.030 to i64
  %i1658 = getelementptr inbounds [6 x [258 x i32]], ptr %i1656, i64 0, i64 %i1657
  %i1659 = add nsw i32 %.123, 14
  %i1660 = sext i32 %i1659 to i64
  %i1661 = getelementptr inbounds i16, ptr %i55, i64 %i1660
  %i1662 = load i16, ptr %i1661, align 2
  %i1663 = zext i16 %i1662 to i64
  %i1664 = getelementptr inbounds [258 x i32], ptr %i1658, i64 0, i64 %i1663
  %i1665 = load i32, ptr %i1664, align 4
  %i1666 = add nsw i32 %i1665, 1
  store i32 %i1666, ptr %i1664, align 4
  %i1667 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1668 = sext i32 %.030 to i64
  %i1669 = getelementptr inbounds [6 x [258 x i32]], ptr %i1667, i64 0, i64 %i1668
  %i1670 = add nsw i32 %.123, 15
  %i1671 = sext i32 %i1670 to i64
  %i1672 = getelementptr inbounds i16, ptr %i55, i64 %i1671
  %i1673 = load i16, ptr %i1672, align 2
  %i1674 = zext i16 %i1673 to i64
  %i1675 = getelementptr inbounds [258 x i32], ptr %i1669, i64 0, i64 %i1674
  %i1676 = load i32, ptr %i1675, align 4
  %i1677 = add nsw i32 %i1676, 1
  store i32 %i1677, ptr %i1675, align 4
  %i1678 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1679 = sext i32 %.030 to i64
  %i1680 = getelementptr inbounds [6 x [258 x i32]], ptr %i1678, i64 0, i64 %i1679
  %i1681 = add nsw i32 %.123, 16
  %i1682 = sext i32 %i1681 to i64
  %i1683 = getelementptr inbounds i16, ptr %i55, i64 %i1682
  %i1684 = load i16, ptr %i1683, align 2
  %i1685 = zext i16 %i1684 to i64
  %i1686 = getelementptr inbounds [258 x i32], ptr %i1680, i64 0, i64 %i1685
  %i1687 = load i32, ptr %i1686, align 4
  %i1688 = add nsw i32 %i1687, 1
  store i32 %i1688, ptr %i1686, align 4
  %i1689 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1690 = sext i32 %.030 to i64
  %i1691 = getelementptr inbounds [6 x [258 x i32]], ptr %i1689, i64 0, i64 %i1690
  %i1692 = add nsw i32 %.123, 17
  %i1693 = sext i32 %i1692 to i64
  %i1694 = getelementptr inbounds i16, ptr %i55, i64 %i1693
  %i1695 = load i16, ptr %i1694, align 2
  %i1696 = zext i16 %i1695 to i64
  %i1697 = getelementptr inbounds [258 x i32], ptr %i1691, i64 0, i64 %i1696
  %i1698 = load i32, ptr %i1697, align 4
  %i1699 = add nsw i32 %i1698, 1
  store i32 %i1699, ptr %i1697, align 4
  %i1700 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1701 = sext i32 %.030 to i64
  %i1702 = getelementptr inbounds [6 x [258 x i32]], ptr %i1700, i64 0, i64 %i1701
  %i1703 = add nsw i32 %.123, 18
  %i1704 = sext i32 %i1703 to i64
  %i1705 = getelementptr inbounds i16, ptr %i55, i64 %i1704
  %i1706 = load i16, ptr %i1705, align 2
  %i1707 = zext i16 %i1706 to i64
  %i1708 = getelementptr inbounds [258 x i32], ptr %i1702, i64 0, i64 %i1707
  %i1709 = load i32, ptr %i1708, align 4
  %i1710 = add nsw i32 %i1709, 1
  store i32 %i1710, ptr %i1708, align 4
  %i1711 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1712 = sext i32 %.030 to i64
  %i1713 = getelementptr inbounds [6 x [258 x i32]], ptr %i1711, i64 0, i64 %i1712
  %i1714 = add nsw i32 %.123, 19
  %i1715 = sext i32 %i1714 to i64
  %i1716 = getelementptr inbounds i16, ptr %i55, i64 %i1715
  %i1717 = load i16, ptr %i1716, align 2
  %i1718 = zext i16 %i1717 to i64
  %i1719 = getelementptr inbounds [258 x i32], ptr %i1713, i64 0, i64 %i1718
  %i1720 = load i32, ptr %i1719, align 4
  %i1721 = add nsw i32 %i1720, 1
  store i32 %i1721, ptr %i1719, align 4
  %i1722 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1723 = sext i32 %.030 to i64
  %i1724 = getelementptr inbounds [6 x [258 x i32]], ptr %i1722, i64 0, i64 %i1723
  %i1725 = add nsw i32 %.123, 20
  %i1726 = sext i32 %i1725 to i64
  %i1727 = getelementptr inbounds i16, ptr %i55, i64 %i1726
  %i1728 = load i16, ptr %i1727, align 2
  %i1729 = zext i16 %i1728 to i64
  %i1730 = getelementptr inbounds [258 x i32], ptr %i1724, i64 0, i64 %i1729
  %i1731 = load i32, ptr %i1730, align 4
  %i1732 = add nsw i32 %i1731, 1
  store i32 %i1732, ptr %i1730, align 4
  %i1733 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1734 = sext i32 %.030 to i64
  %i1735 = getelementptr inbounds [6 x [258 x i32]], ptr %i1733, i64 0, i64 %i1734
  %i1736 = add nsw i32 %.123, 21
  %i1737 = sext i32 %i1736 to i64
  %i1738 = getelementptr inbounds i16, ptr %i55, i64 %i1737
  %i1739 = load i16, ptr %i1738, align 2
  %i1740 = zext i16 %i1739 to i64
  %i1741 = getelementptr inbounds [258 x i32], ptr %i1735, i64 0, i64 %i1740
  %i1742 = load i32, ptr %i1741, align 4
  %i1743 = add nsw i32 %i1742, 1
  store i32 %i1743, ptr %i1741, align 4
  %i1744 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1745 = sext i32 %.030 to i64
  %i1746 = getelementptr inbounds [6 x [258 x i32]], ptr %i1744, i64 0, i64 %i1745
  %i1747 = add nsw i32 %.123, 22
  %i1748 = sext i32 %i1747 to i64
  %i1749 = getelementptr inbounds i16, ptr %i55, i64 %i1748
  %i1750 = load i16, ptr %i1749, align 2
  %i1751 = zext i16 %i1750 to i64
  %i1752 = getelementptr inbounds [258 x i32], ptr %i1746, i64 0, i64 %i1751
  %i1753 = load i32, ptr %i1752, align 4
  %i1754 = add nsw i32 %i1753, 1
  store i32 %i1754, ptr %i1752, align 4
  %i1755 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1756 = sext i32 %.030 to i64
  %i1757 = getelementptr inbounds [6 x [258 x i32]], ptr %i1755, i64 0, i64 %i1756
  %i1758 = add nsw i32 %.123, 23
  %i1759 = sext i32 %i1758 to i64
  %i1760 = getelementptr inbounds i16, ptr %i55, i64 %i1759
  %i1761 = load i16, ptr %i1760, align 2
  %i1762 = zext i16 %i1761 to i64
  %i1763 = getelementptr inbounds [258 x i32], ptr %i1757, i64 0, i64 %i1762
  %i1764 = load i32, ptr %i1763, align 4
  %i1765 = add nsw i32 %i1764, 1
  store i32 %i1765, ptr %i1763, align 4
  %i1766 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1767 = sext i32 %.030 to i64
  %i1768 = getelementptr inbounds [6 x [258 x i32]], ptr %i1766, i64 0, i64 %i1767
  %i1769 = add nsw i32 %.123, 24
  %i1770 = sext i32 %i1769 to i64
  %i1771 = getelementptr inbounds i16, ptr %i55, i64 %i1770
  %i1772 = load i16, ptr %i1771, align 2
  %i1773 = zext i16 %i1772 to i64
  %i1774 = getelementptr inbounds [258 x i32], ptr %i1768, i64 0, i64 %i1773
  %i1775 = load i32, ptr %i1774, align 4
  %i1776 = add nsw i32 %i1775, 1
  store i32 %i1776, ptr %i1774, align 4
  %i1777 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1778 = sext i32 %.030 to i64
  %i1779 = getelementptr inbounds [6 x [258 x i32]], ptr %i1777, i64 0, i64 %i1778
  %i1780 = add nsw i32 %.123, 25
  %i1781 = sext i32 %i1780 to i64
  %i1782 = getelementptr inbounds i16, ptr %i55, i64 %i1781
  %i1783 = load i16, ptr %i1782, align 2
  %i1784 = zext i16 %i1783 to i64
  %i1785 = getelementptr inbounds [258 x i32], ptr %i1779, i64 0, i64 %i1784
  %i1786 = load i32, ptr %i1785, align 4
  %i1787 = add nsw i32 %i1786, 1
  store i32 %i1787, ptr %i1785, align 4
  %i1788 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1789 = sext i32 %.030 to i64
  %i1790 = getelementptr inbounds [6 x [258 x i32]], ptr %i1788, i64 0, i64 %i1789
  %i1791 = add nsw i32 %.123, 26
  %i1792 = sext i32 %i1791 to i64
  %i1793 = getelementptr inbounds i16, ptr %i55, i64 %i1792
  %i1794 = load i16, ptr %i1793, align 2
  %i1795 = zext i16 %i1794 to i64
  %i1796 = getelementptr inbounds [258 x i32], ptr %i1790, i64 0, i64 %i1795
  %i1797 = load i32, ptr %i1796, align 4
  %i1798 = add nsw i32 %i1797, 1
  store i32 %i1798, ptr %i1796, align 4
  %i1799 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1800 = sext i32 %.030 to i64
  %i1801 = getelementptr inbounds [6 x [258 x i32]], ptr %i1799, i64 0, i64 %i1800
  %i1802 = add nsw i32 %.123, 27
  %i1803 = sext i32 %i1802 to i64
  %i1804 = getelementptr inbounds i16, ptr %i55, i64 %i1803
  %i1805 = load i16, ptr %i1804, align 2
  %i1806 = zext i16 %i1805 to i64
  %i1807 = getelementptr inbounds [258 x i32], ptr %i1801, i64 0, i64 %i1806
  %i1808 = load i32, ptr %i1807, align 4
  %i1809 = add nsw i32 %i1808, 1
  store i32 %i1809, ptr %i1807, align 4
  %i1810 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1811 = sext i32 %.030 to i64
  %i1812 = getelementptr inbounds [6 x [258 x i32]], ptr %i1810, i64 0, i64 %i1811
  %i1813 = add nsw i32 %.123, 28
  %i1814 = sext i32 %i1813 to i64
  %i1815 = getelementptr inbounds i16, ptr %i55, i64 %i1814
  %i1816 = load i16, ptr %i1815, align 2
  %i1817 = zext i16 %i1816 to i64
  %i1818 = getelementptr inbounds [258 x i32], ptr %i1812, i64 0, i64 %i1817
  %i1819 = load i32, ptr %i1818, align 4
  %i1820 = add nsw i32 %i1819, 1
  store i32 %i1820, ptr %i1818, align 4
  %i1821 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1822 = sext i32 %.030 to i64
  %i1823 = getelementptr inbounds [6 x [258 x i32]], ptr %i1821, i64 0, i64 %i1822
  %i1824 = add nsw i32 %.123, 29
  %i1825 = sext i32 %i1824 to i64
  %i1826 = getelementptr inbounds i16, ptr %i55, i64 %i1825
  %i1827 = load i16, ptr %i1826, align 2
  %i1828 = zext i16 %i1827 to i64
  %i1829 = getelementptr inbounds [258 x i32], ptr %i1823, i64 0, i64 %i1828
  %i1830 = load i32, ptr %i1829, align 4
  %i1831 = add nsw i32 %i1830, 1
  store i32 %i1831, ptr %i1829, align 4
  %i1832 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1833 = sext i32 %.030 to i64
  %i1834 = getelementptr inbounds [6 x [258 x i32]], ptr %i1832, i64 0, i64 %i1833
  %i1835 = add nsw i32 %.123, 30
  %i1836 = sext i32 %i1835 to i64
  %i1837 = getelementptr inbounds i16, ptr %i55, i64 %i1836
  %i1838 = load i16, ptr %i1837, align 2
  %i1839 = zext i16 %i1838 to i64
  %i1840 = getelementptr inbounds [258 x i32], ptr %i1834, i64 0, i64 %i1839
  %i1841 = load i32, ptr %i1840, align 4
  %i1842 = add nsw i32 %i1841, 1
  store i32 %i1842, ptr %i1840, align 4
  %i1843 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1844 = sext i32 %.030 to i64
  %i1845 = getelementptr inbounds [6 x [258 x i32]], ptr %i1843, i64 0, i64 %i1844
  %i1846 = add nsw i32 %.123, 31
  %i1847 = sext i32 %i1846 to i64
  %i1848 = getelementptr inbounds i16, ptr %i55, i64 %i1847
  %i1849 = load i16, ptr %i1848, align 2
  %i1850 = zext i16 %i1849 to i64
  %i1851 = getelementptr inbounds [258 x i32], ptr %i1845, i64 0, i64 %i1850
  %i1852 = load i32, ptr %i1851, align 4
  %i1853 = add nsw i32 %i1852, 1
  store i32 %i1853, ptr %i1851, align 4
  %i1854 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1855 = sext i32 %.030 to i64
  %i1856 = getelementptr inbounds [6 x [258 x i32]], ptr %i1854, i64 0, i64 %i1855
  %i1857 = add nsw i32 %.123, 32
  %i1858 = sext i32 %i1857 to i64
  %i1859 = getelementptr inbounds i16, ptr %i55, i64 %i1858
  %i1860 = load i16, ptr %i1859, align 2
  %i1861 = zext i16 %i1860 to i64
  %i1862 = getelementptr inbounds [258 x i32], ptr %i1856, i64 0, i64 %i1861
  %i1863 = load i32, ptr %i1862, align 4
  %i1864 = add nsw i32 %i1863, 1
  store i32 %i1864, ptr %i1862, align 4
  %i1865 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1866 = sext i32 %.030 to i64
  %i1867 = getelementptr inbounds [6 x [258 x i32]], ptr %i1865, i64 0, i64 %i1866
  %i1868 = add nsw i32 %.123, 33
  %i1869 = sext i32 %i1868 to i64
  %i1870 = getelementptr inbounds i16, ptr %i55, i64 %i1869
  %i1871 = load i16, ptr %i1870, align 2
  %i1872 = zext i16 %i1871 to i64
  %i1873 = getelementptr inbounds [258 x i32], ptr %i1867, i64 0, i64 %i1872
  %i1874 = load i32, ptr %i1873, align 4
  %i1875 = add nsw i32 %i1874, 1
  store i32 %i1875, ptr %i1873, align 4
  %i1876 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1877 = sext i32 %.030 to i64
  %i1878 = getelementptr inbounds [6 x [258 x i32]], ptr %i1876, i64 0, i64 %i1877
  %i1879 = add nsw i32 %.123, 34
  %i1880 = sext i32 %i1879 to i64
  %i1881 = getelementptr inbounds i16, ptr %i55, i64 %i1880
  %i1882 = load i16, ptr %i1881, align 2
  %i1883 = zext i16 %i1882 to i64
  %i1884 = getelementptr inbounds [258 x i32], ptr %i1878, i64 0, i64 %i1883
  %i1885 = load i32, ptr %i1884, align 4
  %i1886 = add nsw i32 %i1885, 1
  store i32 %i1886, ptr %i1884, align 4
  %i1887 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1888 = sext i32 %.030 to i64
  %i1889 = getelementptr inbounds [6 x [258 x i32]], ptr %i1887, i64 0, i64 %i1888
  %i1890 = add nsw i32 %.123, 35
  %i1891 = sext i32 %i1890 to i64
  %i1892 = getelementptr inbounds i16, ptr %i55, i64 %i1891
  %i1893 = load i16, ptr %i1892, align 2
  %i1894 = zext i16 %i1893 to i64
  %i1895 = getelementptr inbounds [258 x i32], ptr %i1889, i64 0, i64 %i1894
  %i1896 = load i32, ptr %i1895, align 4
  %i1897 = add nsw i32 %i1896, 1
  store i32 %i1897, ptr %i1895, align 4
  %i1898 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1899 = sext i32 %.030 to i64
  %i1900 = getelementptr inbounds [6 x [258 x i32]], ptr %i1898, i64 0, i64 %i1899
  %i1901 = add nsw i32 %.123, 36
  %i1902 = sext i32 %i1901 to i64
  %i1903 = getelementptr inbounds i16, ptr %i55, i64 %i1902
  %i1904 = load i16, ptr %i1903, align 2
  %i1905 = zext i16 %i1904 to i64
  %i1906 = getelementptr inbounds [258 x i32], ptr %i1900, i64 0, i64 %i1905
  %i1907 = load i32, ptr %i1906, align 4
  %i1908 = add nsw i32 %i1907, 1
  store i32 %i1908, ptr %i1906, align 4
  %i1909 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1910 = sext i32 %.030 to i64
  %i1911 = getelementptr inbounds [6 x [258 x i32]], ptr %i1909, i64 0, i64 %i1910
  %i1912 = add nsw i32 %.123, 37
  %i1913 = sext i32 %i1912 to i64
  %i1914 = getelementptr inbounds i16, ptr %i55, i64 %i1913
  %i1915 = load i16, ptr %i1914, align 2
  %i1916 = zext i16 %i1915 to i64
  %i1917 = getelementptr inbounds [258 x i32], ptr %i1911, i64 0, i64 %i1916
  %i1918 = load i32, ptr %i1917, align 4
  %i1919 = add nsw i32 %i1918, 1
  store i32 %i1919, ptr %i1917, align 4
  %i1920 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1921 = sext i32 %.030 to i64
  %i1922 = getelementptr inbounds [6 x [258 x i32]], ptr %i1920, i64 0, i64 %i1921
  %i1923 = add nsw i32 %.123, 38
  %i1924 = sext i32 %i1923 to i64
  %i1925 = getelementptr inbounds i16, ptr %i55, i64 %i1924
  %i1926 = load i16, ptr %i1925, align 2
  %i1927 = zext i16 %i1926 to i64
  %i1928 = getelementptr inbounds [258 x i32], ptr %i1922, i64 0, i64 %i1927
  %i1929 = load i32, ptr %i1928, align 4
  %i1930 = add nsw i32 %i1929, 1
  store i32 %i1930, ptr %i1928, align 4
  %i1931 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1932 = sext i32 %.030 to i64
  %i1933 = getelementptr inbounds [6 x [258 x i32]], ptr %i1931, i64 0, i64 %i1932
  %i1934 = add nsw i32 %.123, 39
  %i1935 = sext i32 %i1934 to i64
  %i1936 = getelementptr inbounds i16, ptr %i55, i64 %i1935
  %i1937 = load i16, ptr %i1936, align 2
  %i1938 = zext i16 %i1937 to i64
  %i1939 = getelementptr inbounds [258 x i32], ptr %i1933, i64 0, i64 %i1938
  %i1940 = load i32, ptr %i1939, align 4
  %i1941 = add nsw i32 %i1940, 1
  store i32 %i1941, ptr %i1939, align 4
  %i1942 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1943 = sext i32 %.030 to i64
  %i1944 = getelementptr inbounds [6 x [258 x i32]], ptr %i1942, i64 0, i64 %i1943
  %i1945 = add nsw i32 %.123, 40
  %i1946 = sext i32 %i1945 to i64
  %i1947 = getelementptr inbounds i16, ptr %i55, i64 %i1946
  %i1948 = load i16, ptr %i1947, align 2
  %i1949 = zext i16 %i1948 to i64
  %i1950 = getelementptr inbounds [258 x i32], ptr %i1944, i64 0, i64 %i1949
  %i1951 = load i32, ptr %i1950, align 4
  %i1952 = add nsw i32 %i1951, 1
  store i32 %i1952, ptr %i1950, align 4
  %i1953 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1954 = sext i32 %.030 to i64
  %i1955 = getelementptr inbounds [6 x [258 x i32]], ptr %i1953, i64 0, i64 %i1954
  %i1956 = add nsw i32 %.123, 41
  %i1957 = sext i32 %i1956 to i64
  %i1958 = getelementptr inbounds i16, ptr %i55, i64 %i1957
  %i1959 = load i16, ptr %i1958, align 2
  %i1960 = zext i16 %i1959 to i64
  %i1961 = getelementptr inbounds [258 x i32], ptr %i1955, i64 0, i64 %i1960
  %i1962 = load i32, ptr %i1961, align 4
  %i1963 = add nsw i32 %i1962, 1
  store i32 %i1963, ptr %i1961, align 4
  %i1964 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1965 = sext i32 %.030 to i64
  %i1966 = getelementptr inbounds [6 x [258 x i32]], ptr %i1964, i64 0, i64 %i1965
  %i1967 = add nsw i32 %.123, 42
  %i1968 = sext i32 %i1967 to i64
  %i1969 = getelementptr inbounds i16, ptr %i55, i64 %i1968
  %i1970 = load i16, ptr %i1969, align 2
  %i1971 = zext i16 %i1970 to i64
  %i1972 = getelementptr inbounds [258 x i32], ptr %i1966, i64 0, i64 %i1971
  %i1973 = load i32, ptr %i1972, align 4
  %i1974 = add nsw i32 %i1973, 1
  store i32 %i1974, ptr %i1972, align 4
  %i1975 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1976 = sext i32 %.030 to i64
  %i1977 = getelementptr inbounds [6 x [258 x i32]], ptr %i1975, i64 0, i64 %i1976
  %i1978 = add nsw i32 %.123, 43
  %i1979 = sext i32 %i1978 to i64
  %i1980 = getelementptr inbounds i16, ptr %i55, i64 %i1979
  %i1981 = load i16, ptr %i1980, align 2
  %i1982 = zext i16 %i1981 to i64
  %i1983 = getelementptr inbounds [258 x i32], ptr %i1977, i64 0, i64 %i1982
  %i1984 = load i32, ptr %i1983, align 4
  %i1985 = add nsw i32 %i1984, 1
  store i32 %i1985, ptr %i1983, align 4
  %i1986 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1987 = sext i32 %.030 to i64
  %i1988 = getelementptr inbounds [6 x [258 x i32]], ptr %i1986, i64 0, i64 %i1987
  %i1989 = add nsw i32 %.123, 44
  %i1990 = sext i32 %i1989 to i64
  %i1991 = getelementptr inbounds i16, ptr %i55, i64 %i1990
  %i1992 = load i16, ptr %i1991, align 2
  %i1993 = zext i16 %i1992 to i64
  %i1994 = getelementptr inbounds [258 x i32], ptr %i1988, i64 0, i64 %i1993
  %i1995 = load i32, ptr %i1994, align 4
  %i1996 = add nsw i32 %i1995, 1
  store i32 %i1996, ptr %i1994, align 4
  %i1997 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i1998 = sext i32 %.030 to i64
  %i1999 = getelementptr inbounds [6 x [258 x i32]], ptr %i1997, i64 0, i64 %i1998
  %i2000 = add nsw i32 %.123, 45
  %i2001 = sext i32 %i2000 to i64
  %i2002 = getelementptr inbounds i16, ptr %i55, i64 %i2001
  %i2003 = load i16, ptr %i2002, align 2
  %i2004 = zext i16 %i2003 to i64
  %i2005 = getelementptr inbounds [258 x i32], ptr %i1999, i64 0, i64 %i2004
  %i2006 = load i32, ptr %i2005, align 4
  %i2007 = add nsw i32 %i2006, 1
  store i32 %i2007, ptr %i2005, align 4
  %i2008 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i2009 = sext i32 %.030 to i64
  %i2010 = getelementptr inbounds [6 x [258 x i32]], ptr %i2008, i64 0, i64 %i2009
  %i2011 = add nsw i32 %.123, 46
  %i2012 = sext i32 %i2011 to i64
  %i2013 = getelementptr inbounds i16, ptr %i55, i64 %i2012
  %i2014 = load i16, ptr %i2013, align 2
  %i2015 = zext i16 %i2014 to i64
  %i2016 = getelementptr inbounds [258 x i32], ptr %i2010, i64 0, i64 %i2015
  %i2017 = load i32, ptr %i2016, align 4
  %i2018 = add nsw i32 %i2017, 1
  store i32 %i2018, ptr %i2016, align 4
  %i2019 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i2020 = sext i32 %.030 to i64
  %i2021 = getelementptr inbounds [6 x [258 x i32]], ptr %i2019, i64 0, i64 %i2020
  %i2022 = add nsw i32 %.123, 47
  %i2023 = sext i32 %i2022 to i64
  %i2024 = getelementptr inbounds i16, ptr %i55, i64 %i2023
  %i2025 = load i16, ptr %i2024, align 2
  %i2026 = zext i16 %i2025 to i64
  %i2027 = getelementptr inbounds [258 x i32], ptr %i2021, i64 0, i64 %i2026
  %i2028 = load i32, ptr %i2027, align 4
  %i2029 = add nsw i32 %i2028, 1
  store i32 %i2029, ptr %i2027, align 4
  %i2030 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i2031 = sext i32 %.030 to i64
  %i2032 = getelementptr inbounds [6 x [258 x i32]], ptr %i2030, i64 0, i64 %i2031
  %i2033 = add nsw i32 %.123, 48
  %i2034 = sext i32 %i2033 to i64
  %i2035 = getelementptr inbounds i16, ptr %i55, i64 %i2034
  %i2036 = load i16, ptr %i2035, align 2
  %i2037 = zext i16 %i2036 to i64
  %i2038 = getelementptr inbounds [258 x i32], ptr %i2032, i64 0, i64 %i2037
  %i2039 = load i32, ptr %i2038, align 4
  %i2040 = add nsw i32 %i2039, 1
  store i32 %i2040, ptr %i2038, align 4
  %i2041 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i2042 = sext i32 %.030 to i64
  %i2043 = getelementptr inbounds [6 x [258 x i32]], ptr %i2041, i64 0, i64 %i2042
  %i2044 = add nsw i32 %.123, 49
  %i2045 = sext i32 %i2044 to i64
  %i2046 = getelementptr inbounds i16, ptr %i55, i64 %i2045
  %i2047 = load i16, ptr %i2046, align 2
  %i2048 = zext i16 %i2047 to i64
  %i2049 = getelementptr inbounds [258 x i32], ptr %i2043, i64 0, i64 %i2048
  %i2050 = load i32, ptr %i2049, align 4
  %i2051 = add nsw i32 %i2050, 1
  store i32 %i2051, ptr %i2049, align 4
  br label %bb2069

bb2052:                                           ; preds = %bb1497, %bb1485
  br label %bb2053

bb2053:                                           ; preds = %bb2055, %bb2052
  %.19 = phi i32 [ %.123, %bb2052 ], [ %i2067, %bb2055 ]
  %i2054 = icmp sle i32 %.19, %.227
  br i1 %i2054, label %bb2055, label %bb2069

bb2055:                                           ; preds = %bb2053
  %i2056 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i2057 = sext i32 %.030 to i64
  %i2058 = getelementptr inbounds [6 x [258 x i32]], ptr %i2056, i64 0, i64 %i2057
  %i2059 = sext i32 %.19 to i64
  %i2060 = getelementptr inbounds i16, ptr %i55, i64 %i2059
  %i2061 = load i16, ptr %i2060, align 2
  %i2062 = zext i16 %i2061 to i64
  %i2063 = getelementptr inbounds [258 x i32], ptr %i2058, i64 0, i64 %i2062
  %i2064 = load i32, ptr %i2063, align 4
  %i2065 = add nsw i32 %i2064, 1
  store i32 %i2065, ptr %i2063, align 4
  %i2067 = add nsw i32 %.19, 1
  br label %bb2053, !llvm.loop !25

bb2069:                                           ; preds = %bb2053, %bb1501
  %i2070 = add nsw i32 %.227, 1
  br label %bb291

bb2071:                                           ; preds = %bb291
  %i2072 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 28
  %i2073 = load i32, ptr %i2072, align 8
  %i2074 = icmp sge i32 %i2073, 3
  br i1 %i2074, label %bb2075, label %bb2093

bb2075:                                           ; preds = %bb2071
  %i2076 = load ptr, ptr @stderr, align 8
  %i2077 = add nsw i32 %.034, 1
  %i2078 = sdiv i32 %.029, 8
  %i2079 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i2076, ptr noundef @.str.4, i32 noundef %i2077, i32 noundef %i2078) #3
  br label %bb2080

bb2080:                                           ; preds = %bb2082, %bb2075
  %.6 = phi i32 [ 0, %bb2075 ], [ %i2089, %bb2082 ]
  %i2081 = icmp slt i32 %.6, %.346
  br i1 %i2081, label %bb2082, label %bb2090

bb2082:                                           ; preds = %bb2080
  %i2083 = load ptr, ptr @stderr, align 8
  %i2084 = sext i32 %.6 to i64
  %i2085 = getelementptr inbounds [6 x i32], ptr %i51, i64 0, i64 %i2084
  %i2086 = load i32, ptr %i2085, align 4
  %i2087 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i2083, ptr noundef @.str.5, i32 noundef %i2086) #3
  %i2089 = add nsw i32 %.6, 1
  br label %bb2080, !llvm.loop !26

bb2090:                                           ; preds = %bb2080
  %i2091 = load ptr, ptr @stderr, align 8
  %i2092 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i2091, ptr noundef @.str.6) #3
  br label %bb2093

bb2093:                                           ; preds = %bb2090, %bb2071
  br label %bb2094

bb2094:                                           ; preds = %bb2096, %bb2093
  %.7 = phi i32 [ 0, %bb2093 ], [ %i2106, %bb2096 ]
  %i2095 = icmp slt i32 %.7, %.346
  br i1 %i2095, label %bb2096, label %bb2108

bb2096:                                           ; preds = %bb2094
  %i2097 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i2098 = sext i32 %.7 to i64
  %i2099 = getelementptr inbounds [6 x [258 x i8]], ptr %i2097, i64 0, i64 %i2098
  %i2100 = getelementptr inbounds [258 x i8], ptr %i2099, i64 0, i64 0
  %i2101 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 37
  %i2102 = sext i32 %.7 to i64
  %i2103 = getelementptr inbounds [6 x [258 x i32]], ptr %i2101, i64 0, i64 %i2102
  %i2104 = getelementptr inbounds [258 x i32], ptr %i2103, i64 0, i64 0
  call void @BZ2_hbMakeCodeLengths(ptr noundef %i2100, ptr noundef %i2104, i32 noundef %i71, i32 noundef 17)
  %i2106 = add nsw i32 %.7, 1
  br label %bb2094, !llvm.loop !27

bb2108:                                           ; preds = %bb2094
  %i2109 = add nsw i32 %.034, 1
  br label %bb200, !llvm.loop !28

bb2110:                                           ; preds = %bb200
  %i2111 = icmp slt i32 %.346, 8
  br i1 %i2111, label %bb2113, label %bb2112

bb2112:                                           ; preds = %bb2110
  call void @BZ2_bz__AssertH__fail(i32 noundef 3002)
  br label %bb2113

bb2113:                                           ; preds = %bb2112, %bb2110
  %i2114 = icmp slt i32 %.035, 32768
  %i2116 = icmp sle i32 %.035, 18002
  %or.cond3030 = and i1 %i2114, %i2116
  br i1 %or.cond3030, label %bb2118, label %bb2117

bb2117:                                           ; preds = %bb2113
  call void @BZ2_bz__AssertH__fail(i32 noundef 3003)
  br label %bb2118

bb2118:                                           ; preds = %bb2113, %bb2117
  br label %bb2119

bb2119:                                           ; preds = %bb2121, %bb2118
  %.210 = phi i32 [ 0, %bb2118 ], [ %i2126, %bb2121 ]
  %i2120 = icmp slt i32 %.210, %.346
  br i1 %i2120, label %bb2121, label %bb2128

bb2121:                                           ; preds = %bb2119
  %i2122 = trunc i32 %.210 to i8
  %i2123 = sext i32 %.210 to i64
  %i2124 = getelementptr inbounds [6 x i8], ptr %i52, i64 0, i64 %i2123
  store i8 %i2122, ptr %i2124, align 1
  %i2126 = add nsw i32 %.210, 1
  br label %bb2119, !llvm.loop !29

bb2128:                                           ; preds = %bb2119, %bb2149
  %.311 = phi i32 [ %i2156, %bb2149 ], [ 0, %bb2119 ]
  %i2129 = icmp slt i32 %.311, %.035
  br i1 %i2129, label %bb2130, label %bb2158

bb2130:                                           ; preds = %bb2128
  %i2131 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 33
  %i2132 = sext i32 %.311 to i64
  %i2133 = getelementptr inbounds [18002 x i8], ptr %i2131, i64 0, i64 %i2132
  %i2134 = load i8, ptr %i2133, align 1
  %i2135 = sext i32 0 to i64
  %i2136 = getelementptr inbounds [6 x i8], ptr %i52, i64 0, i64 %i2135
  %i2137 = load i8, ptr %i2136, align 1
  br label %bb2138

bb2138:                                           ; preds = %bb2142, %bb2130
  %.037 = phi i8 [ %i2137, %bb2130 ], [ %i2146, %bb2142 ]
  %.018 = phi i32 [ 0, %bb2130 ], [ %i2143, %bb2142 ]
  %i2139 = zext i8 %i2134 to i32
  %i2140 = zext i8 %.037 to i32
  %i2141 = icmp ne i32 %i2139, %i2140
  br i1 %i2141, label %bb2142, label %bb2149

bb2142:                                           ; preds = %bb2138
  %i2143 = add nsw i32 %.018, 1
  %i2144 = sext i32 %i2143 to i64
  %i2145 = getelementptr inbounds [6 x i8], ptr %i52, i64 0, i64 %i2144
  %i2146 = load i8, ptr %i2145, align 1
  %i2147 = sext i32 %i2143 to i64
  %i2148 = getelementptr inbounds [6 x i8], ptr %i52, i64 0, i64 %i2147
  store i8 %.037, ptr %i2148, align 1
  br label %bb2138, !llvm.loop !30

bb2149:                                           ; preds = %bb2138
  %i2150 = getelementptr inbounds [6 x i8], ptr %i52, i64 0, i64 0
  store i8 %.037, ptr %i2150, align 1
  %i2151 = trunc i32 %.018 to i8
  %i2152 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 34
  %i2153 = sext i32 %.311 to i64
  %i2154 = getelementptr inbounds [18002 x i8], ptr %i2152, i64 0, i64 %i2153
  store i8 %i2151, ptr %i2154, align 1
  %i2156 = add nsw i32 %.311, 1
  br label %bb2128, !llvm.loop !31

bb2158:                                           ; preds = %bb2128, %bb2206
  %.8 = phi i32 [ %i2216, %bb2206 ], [ 0, %bb2128 ]
  %i2159 = icmp slt i32 %.8, %.346
  br i1 %i2159, label %bb2161, label %bb2218

bb2161:                                           ; preds = %bb2158, %bb2198
  %.040 = phi i32 [ %.141, %bb2198 ], [ 0, %bb2158 ]
  %.038 = phi i32 [ %.139, %bb2198 ], [ 32, %bb2158 ]
  %.412 = phi i32 [ %i2199, %bb2198 ], [ 0, %bb2158 ]
  %i2162 = icmp slt i32 %.412, %i71
  br i1 %i2162, label %bb2163, label %bb2200

bb2163:                                           ; preds = %bb2161
  %i2164 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i2165 = sext i32 %.8 to i64
  %i2166 = getelementptr inbounds [6 x [258 x i8]], ptr %i2164, i64 0, i64 %i2165
  %i2167 = sext i32 %.412 to i64
  %i2168 = getelementptr inbounds [258 x i8], ptr %i2166, i64 0, i64 %i2167
  %i2169 = load i8, ptr %i2168, align 1
  %i2170 = zext i8 %i2169 to i32
  %i2171 = icmp sgt i32 %i2170, %.040
  br i1 %i2171, label %bb2172, label %bb2180

bb2172:                                           ; preds = %bb2163
  %i2173 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i2174 = sext i32 %.8 to i64
  %i2175 = getelementptr inbounds [6 x [258 x i8]], ptr %i2173, i64 0, i64 %i2174
  %i2176 = sext i32 %.412 to i64
  %i2177 = getelementptr inbounds [258 x i8], ptr %i2175, i64 0, i64 %i2176
  %i2178 = load i8, ptr %i2177, align 1
  %i2179 = zext i8 %i2178 to i32
  br label %bb2180

bb2180:                                           ; preds = %bb2172, %bb2163
  %.141 = phi i32 [ %i2179, %bb2172 ], [ %.040, %bb2163 ]
  %i2181 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i2182 = sext i32 %.8 to i64
  %i2183 = getelementptr inbounds [6 x [258 x i8]], ptr %i2181, i64 0, i64 %i2182
  %i2184 = sext i32 %.412 to i64
  %i2185 = getelementptr inbounds [258 x i8], ptr %i2183, i64 0, i64 %i2184
  %i2186 = load i8, ptr %i2185, align 1
  %i2187 = zext i8 %i2186 to i32
  %i2188 = icmp slt i32 %i2187, %.038
  br i1 %i2188, label %bb2189, label %bb2198

bb2189:                                           ; preds = %bb2180
  %i2190 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i2191 = sext i32 %.8 to i64
  %i2192 = getelementptr inbounds [6 x [258 x i8]], ptr %i2190, i64 0, i64 %i2191
  %i2193 = sext i32 %.412 to i64
  %i2194 = getelementptr inbounds [258 x i8], ptr %i2192, i64 0, i64 %i2193
  %i2195 = load i8, ptr %i2194, align 1
  %i2196 = zext i8 %i2195 to i32
  br label %bb2198

bb2198:                                           ; preds = %bb2180, %bb2189
  %.139 = phi i32 [ %i2196, %bb2189 ], [ %.038, %bb2180 ]
  %i2199 = add nsw i32 %.412, 1
  br label %bb2161, !llvm.loop !32

bb2200:                                           ; preds = %bb2161
  %i2201 = icmp sgt i32 %.040, 17
  br i1 %i2201, label %bb2202, label %bb2203

bb2202:                                           ; preds = %bb2200
  call void @BZ2_bz__AssertH__fail(i32 noundef 3004)
  br label %bb2203

bb2203:                                           ; preds = %bb2202, %bb2200
  %i2204 = icmp slt i32 %.038, 1
  br i1 %i2204, label %bb2205, label %bb2206

bb2205:                                           ; preds = %bb2203
  call void @BZ2_bz__AssertH__fail(i32 noundef 3005)
  br label %bb2206

bb2206:                                           ; preds = %bb2205, %bb2203
  %i2207 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 36
  %i2208 = sext i32 %.8 to i64
  %i2209 = getelementptr inbounds [6 x [258 x i32]], ptr %i2207, i64 0, i64 %i2208
  %i2210 = getelementptr inbounds [258 x i32], ptr %i2209, i64 0, i64 0
  %i2211 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i2212 = sext i32 %.8 to i64
  %i2213 = getelementptr inbounds [6 x [258 x i8]], ptr %i2211, i64 0, i64 %i2212
  %i2214 = getelementptr inbounds [258 x i8], ptr %i2213, i64 0, i64 0
  call void @BZ2_hbAssignCodes(ptr noundef %i2210, ptr noundef %i2214, i32 noundef %.038, i32 noundef %.040, i32 noundef %i71)
  %i2216 = add nsw i32 %.8, 1
  br label %bb2158, !llvm.loop !33

bb2218:                                           ; preds = %bb2158, %bb2240
  %.513 = phi i32 [ %i2241, %bb2240 ], [ 0, %bb2158 ]
  %i2219 = icmp slt i32 %.513, 16
  br i1 %i2219, label %bb2220, label %bb2242

bb2220:                                           ; preds = %bb2218
  %i2221 = sext i32 %.513 to i64
  %i2222 = getelementptr inbounds [16 x i8], ptr %i53, i64 0, i64 %i2221
  store i8 0, ptr %i2222, align 1
  br label %bb2223

bb2223:                                           ; preds = %bb2237, %bb2220
  %.119 = phi i32 [ 0, %bb2220 ], [ %i2238, %bb2237 ]
  %i2224 = icmp slt i32 %.119, 16
  br i1 %i2224, label %bb2225, label %bb2240

bb2225:                                           ; preds = %bb2223
  %i2226 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 22
  %i2227 = mul nsw i32 %.513, 16
  %i2228 = add nsw i32 %i2227, %.119
  %i2229 = sext i32 %i2228 to i64
  %i2230 = getelementptr inbounds [256 x i8], ptr %i2226, i64 0, i64 %i2229
  %i2231 = load i8, ptr %i2230, align 1
  %i2232 = icmp ne i8 %i2231, 0
  br i1 %i2232, label %bb2233, label %bb2237

bb2233:                                           ; preds = %bb2225
  %i2234 = sext i32 %.513 to i64
  %i2235 = getelementptr inbounds [16 x i8], ptr %i53, i64 0, i64 %i2234
  store i8 1, ptr %i2235, align 1
  br label %bb2237

bb2237:                                           ; preds = %bb2225, %bb2233
  %i2238 = add nsw i32 %.119, 1
  br label %bb2223, !llvm.loop !34

bb2240:                                           ; preds = %bb2223
  %i2241 = add nsw i32 %.513, 1
  br label %bb2218, !llvm.loop !35

bb2242:                                           ; preds = %bb2218
  %i2243 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 19
  %i2244 = load i32, ptr %i2243, align 4
  br label %bb2245

bb2245:                                           ; preds = %bb2255, %bb2242
  %.614 = phi i32 [ 0, %bb2242 ], [ %i2256, %bb2255 ]
  %i2246 = icmp slt i32 %.614, 16
  br i1 %i2246, label %bb2247, label %bb2258

bb2247:                                           ; preds = %bb2245
  %i2248 = sext i32 %.614 to i64
  %i2249 = getelementptr inbounds [16 x i8], ptr %i53, i64 0, i64 %i2248
  %i2250 = load i8, ptr %i2249, align 1
  %i2251 = icmp ne i8 %i2250, 0
  br i1 %i2251, label %bb2252, label %bb2253

bb2252:                                           ; preds = %bb2247
  call void @bsW(ptr noundef %arg, i32 noundef 1, i32 noundef 1)
  br label %bb2255

bb2253:                                           ; preds = %bb2247
  call void @bsW(ptr noundef %arg, i32 noundef 1, i32 noundef 0)
  br label %bb2255

bb2255:                                           ; preds = %bb2252, %bb2253
  %i2256 = add nsw i32 %.614, 1
  br label %bb2245, !llvm.loop !36

bb2258:                                           ; preds = %bb2245, %bb2283
  %.715 = phi i32 [ %i2284, %bb2283 ], [ 0, %bb2245 ]
  %i2259 = icmp slt i32 %.715, 16
  br i1 %i2259, label %bb2260, label %bb2285

bb2260:                                           ; preds = %bb2258
  %i2261 = sext i32 %.715 to i64
  %i2262 = getelementptr inbounds [16 x i8], ptr %i53, i64 0, i64 %i2261
  %i2263 = load i8, ptr %i2262, align 1
  %i2264 = icmp ne i8 %i2263, 0
  br i1 %i2264, label %bb2266, label %bb2283

bb2266:                                           ; preds = %bb2260, %bb2279
  %.220 = phi i32 [ %i2280, %bb2279 ], [ 0, %bb2260 ]
  %i2267 = icmp slt i32 %.220, 16
  br i1 %i2267, label %bb2268, label %bb2283

bb2268:                                           ; preds = %bb2266
  %i2269 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 22
  %i2270 = mul nsw i32 %.715, 16
  %i2271 = add nsw i32 %i2270, %.220
  %i2272 = sext i32 %i2271 to i64
  %i2273 = getelementptr inbounds [256 x i8], ptr %i2269, i64 0, i64 %i2272
  %i2274 = load i8, ptr %i2273, align 1
  %i2275 = icmp ne i8 %i2274, 0
  br i1 %i2275, label %bb2276, label %bb2277

bb2276:                                           ; preds = %bb2268
  call void @bsW(ptr noundef %arg, i32 noundef 1, i32 noundef 1)
  br label %bb2279

bb2277:                                           ; preds = %bb2268
  call void @bsW(ptr noundef %arg, i32 noundef 1, i32 noundef 0)
  br label %bb2279

bb2279:                                           ; preds = %bb2276, %bb2277
  %i2280 = add nsw i32 %.220, 1
  br label %bb2266, !llvm.loop !37

bb2283:                                           ; preds = %bb2260, %bb2266
  %i2284 = add nsw i32 %.715, 1
  br label %bb2258, !llvm.loop !38

bb2285:                                           ; preds = %bb2258
  %i2286 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 28
  %i2287 = load i32, ptr %i2286, align 8
  %i2288 = icmp sge i32 %i2287, 3
  br i1 %i2288, label %bb2289, label %bb2295

bb2289:                                           ; preds = %bb2285
  %i2290 = load ptr, ptr @stderr, align 8
  %i2291 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 19
  %i2292 = load i32, ptr %i2291, align 4
  %i2293 = sub nsw i32 %i2292, %i2244
  %i2294 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i2290, ptr noundef @.str.7, i32 noundef %i2293) #3
  br label %bb2295

bb2295:                                           ; preds = %bb2289, %bb2285
  %i2296 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 19
  %i2297 = load i32, ptr %i2296, align 4
  call void @bsW(ptr noundef %arg, i32 noundef 3, i32 noundef %.346)
  call void @bsW(ptr noundef %arg, i32 noundef 15, i32 noundef %.035)
  br label %bb2298

bb2298:                                           ; preds = %bb2311, %bb2295
  %.816 = phi i32 [ 0, %bb2295 ], [ %i2313, %bb2311 ]
  %i2299 = icmp slt i32 %.816, %.035
  br i1 %i2299, label %bb2301, label %bb2314

bb2301:                                           ; preds = %bb2298, %bb2308
  %.321 = phi i32 [ %i2310, %bb2308 ], [ 0, %bb2298 ]
  %i2302 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 34
  %i2303 = sext i32 %.816 to i64
  %i2304 = getelementptr inbounds [18002 x i8], ptr %i2302, i64 0, i64 %i2303
  %i2305 = load i8, ptr %i2304, align 1
  %i2306 = zext i8 %i2305 to i32
  %i2307 = icmp slt i32 %.321, %i2306
  br i1 %i2307, label %bb2308, label %bb2311

bb2308:                                           ; preds = %bb2301
  call void @bsW(ptr noundef %arg, i32 noundef 1, i32 noundef 1)
  %i2310 = add nsw i32 %.321, 1
  br label %bb2301, !llvm.loop !39

bb2311:                                           ; preds = %bb2301
  call void @bsW(ptr noundef %arg, i32 noundef 1, i32 noundef 0)
  %i2313 = add nsw i32 %.816, 1
  br label %bb2298, !llvm.loop !40

bb2314:                                           ; preds = %bb2298
  %i2315 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 28
  %i2316 = load i32, ptr %i2315, align 8
  %i2317 = icmp sge i32 %i2316, 3
  br i1 %i2317, label %bb2318, label %bb2324

bb2318:                                           ; preds = %bb2314
  %i2319 = load ptr, ptr @stderr, align 8
  %i2320 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 19
  %i2321 = load i32, ptr %i2320, align 4
  %i2322 = sub nsw i32 %i2321, %i2297
  %i2323 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i2319, ptr noundef @.str.8, i32 noundef %i2322) #3
  br label %bb2324

bb2324:                                           ; preds = %bb2318, %bb2314
  %i2325 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 19
  %i2326 = load i32, ptr %i2325, align 4
  br label %bb2327

bb2327:                                           ; preds = %bb2366, %bb2324
  %.9 = phi i32 [ 0, %bb2324 ], [ %i2367, %bb2366 ]
  %i2328 = icmp slt i32 %.9, %.346
  br i1 %i2328, label %bb2329, label %bb2368

bb2329:                                           ; preds = %bb2327
  %i2330 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i2331 = sext i32 %.9 to i64
  %i2332 = getelementptr inbounds [6 x [258 x i8]], ptr %i2330, i64 0, i64 %i2331
  %i2333 = getelementptr inbounds [258 x i8], ptr %i2332, i64 0, i64 0
  %i2334 = load i8, ptr %i2333, align 2
  %i2335 = zext i8 %i2334 to i32
  call void @bsW(ptr noundef %arg, i32 noundef 5, i32 noundef %i2335)
  br label %bb2336

bb2336:                                           ; preds = %bb2362, %bb2329
  %.917 = phi i32 [ 0, %bb2329 ], [ %i2364, %bb2362 ]
  %.0 = phi i32 [ %i2335, %bb2329 ], [ %.2, %bb2362 ]
  %i2337 = icmp slt i32 %.917, %i71
  br i1 %i2337, label %bb2339, label %bb2366

bb2339:                                           ; preds = %bb2336, %bb2348
  %.1 = phi i32 [ %i2349, %bb2348 ], [ %.0, %bb2336 ]
  %i2340 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i2341 = sext i32 %.9 to i64
  %i2342 = getelementptr inbounds [6 x [258 x i8]], ptr %i2340, i64 0, i64 %i2341
  %i2343 = sext i32 %.917 to i64
  %i2344 = getelementptr inbounds [258 x i8], ptr %i2342, i64 0, i64 %i2343
  %i2345 = load i8, ptr %i2344, align 1
  %i2346 = zext i8 %i2345 to i32
  %i2347 = icmp slt i32 %.1, %i2346
  br i1 %i2347, label %bb2348, label %bb2351

bb2348:                                           ; preds = %bb2339
  call void @bsW(ptr noundef %arg, i32 noundef 2, i32 noundef 2)
  %i2349 = add nsw i32 %.1, 1
  br label %bb2339, !llvm.loop !41

bb2351:                                           ; preds = %bb2339, %bb2360
  %.2 = phi i32 [ %i2361, %bb2360 ], [ %.1, %bb2339 ]
  %i2352 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i2353 = sext i32 %.9 to i64
  %i2354 = getelementptr inbounds [6 x [258 x i8]], ptr %i2352, i64 0, i64 %i2353
  %i2355 = sext i32 %.917 to i64
  %i2356 = getelementptr inbounds [258 x i8], ptr %i2354, i64 0, i64 %i2355
  %i2357 = load i8, ptr %i2356, align 1
  %i2358 = zext i8 %i2357 to i32
  %i2359 = icmp sgt i32 %.2, %i2358
  br i1 %i2359, label %bb2360, label %bb2362

bb2360:                                           ; preds = %bb2351
  call void @bsW(ptr noundef %arg, i32 noundef 2, i32 noundef 3)
  %i2361 = add nsw i32 %.2, -1
  br label %bb2351, !llvm.loop !42

bb2362:                                           ; preds = %bb2351
  call void @bsW(ptr noundef %arg, i32 noundef 1, i32 noundef 0)
  %i2364 = add nsw i32 %.917, 1
  br label %bb2336, !llvm.loop !43

bb2366:                                           ; preds = %bb2336
  %i2367 = add nsw i32 %.9, 1
  br label %bb2327, !llvm.loop !44

bb2368:                                           ; preds = %bb2327
  %i2369 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 28
  %i2370 = load i32, ptr %i2369, align 8
  %i2371 = icmp sge i32 %i2370, 3
  br i1 %i2371, label %bb2372, label %bb2378

bb2372:                                           ; preds = %bb2368
  %i2373 = load ptr, ptr @stderr, align 8
  %i2374 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 19
  %i2375 = load i32, ptr %i2374, align 4
  %i2376 = sub nsw i32 %i2375, %i2326
  %i2377 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i2373, ptr noundef @.str.9, i32 noundef %i2376) #3
  br label %bb2378

bb2378:                                           ; preds = %bb2372, %bb2368
  %i2379 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 19
  %i2380 = load i32, ptr %i2379, align 4
  br label %bb2381

bb2381:                                           ; preds = %bb3011, %bb2378
  %.042 = phi i32 [ 0, %bb2378 ], [ %i3013, %bb3011 ]
  %.224 = phi i32 [ 0, %bb2378 ], [ %i3012, %bb3011 ]
  %i2382 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 31
  %i2383 = load i32, ptr %i2382, align 4
  %i2384 = icmp sge i32 %.224, %i2383
  br i1 %i2384, label %bb3014, label %bb2386

bb2386:                                           ; preds = %bb2381
  %i2387 = add nsw i32 %.224, 50
  %i2388 = sub nsw i32 %i2387, 1
  %i2389 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 31
  %i2390 = load i32, ptr %i2389, align 4
  %i2391 = icmp sge i32 %i2388, %i2390
  br i1 %i2391, label %bb2392, label %bb2396

bb2392:                                           ; preds = %bb2386
  %i2393 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 31
  %i2394 = load i32, ptr %i2393, align 4
  %i2395 = sub nsw i32 %i2394, 1
  br label %bb2396

bb2396:                                           ; preds = %bb2392, %bb2386
  %.328 = phi i32 [ %i2395, %bb2392 ], [ %i2388, %bb2386 ]
  %i2397 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 33
  %i2398 = sext i32 %.042 to i64
  %i2399 = getelementptr inbounds [18002 x i8], ptr %i2397, i64 0, i64 %i2398
  %i2400 = load i8, ptr %i2399, align 1
  %i2401 = zext i8 %i2400 to i32
  %i2402 = icmp slt i32 %i2401, %.346
  br i1 %i2402, label %bb2404, label %bb2403

bb2403:                                           ; preds = %bb2396
  call void @BZ2_bz__AssertH__fail(i32 noundef 3006)
  br label %bb2404

bb2404:                                           ; preds = %bb2403, %bb2396
  %i2405 = icmp eq i32 %.346, 6
  br i1 %i2405, label %bb2406, label %bb2977

bb2406:                                           ; preds = %bb2404
  %i2407 = sub nsw i32 %.328, %.224
  %i2408 = add nsw i32 %i2407, 1
  %i2409 = icmp eq i32 50, %i2408
  br i1 %i2409, label %bb2410, label %bb2977

bb2410:                                           ; preds = %bb2406
  %i2411 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i2412 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 33
  %i2413 = sext i32 %.042 to i64
  %i2414 = getelementptr inbounds [18002 x i8], ptr %i2412, i64 0, i64 %i2413
  %i2415 = load i8, ptr %i2414, align 1
  %i2416 = zext i8 %i2415 to i64
  %i2417 = getelementptr inbounds [6 x [258 x i8]], ptr %i2411, i64 0, i64 %i2416
  %i2418 = getelementptr inbounds [258 x i8], ptr %i2417, i64 0, i64 0
  %i2419 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 36
  %i2420 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 33
  %i2421 = sext i32 %.042 to i64
  %i2422 = getelementptr inbounds [18002 x i8], ptr %i2420, i64 0, i64 %i2421
  %i2423 = load i8, ptr %i2422, align 1
  %i2424 = zext i8 %i2423 to i64
  %i2425 = getelementptr inbounds [6 x [258 x i32]], ptr %i2419, i64 0, i64 %i2424
  %i2426 = getelementptr inbounds [258 x i32], ptr %i2425, i64 0, i64 0
  %i2427 = add nsw i32 %.224, 0
  %i2428 = sext i32 %i2427 to i64
  %i2429 = getelementptr inbounds i16, ptr %i55, i64 %i2428
  %i2430 = load i16, ptr %i2429, align 2
  %i2431 = zext i16 %i2430 to i64
  %i2432 = getelementptr inbounds i8, ptr %i2418, i64 %i2431
  %i2433 = load i8, ptr %i2432, align 1
  %i2434 = zext i8 %i2433 to i32
  %i2435 = zext i16 %i2430 to i64
  %i2436 = getelementptr inbounds i32, ptr %i2426, i64 %i2435
  %i2437 = load i32, ptr %i2436, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2434, i32 noundef %i2437)
  %i2438 = add nsw i32 %.224, 1
  %i2439 = sext i32 %i2438 to i64
  %i2440 = getelementptr inbounds i16, ptr %i55, i64 %i2439
  %i2441 = load i16, ptr %i2440, align 2
  %i2442 = zext i16 %i2441 to i64
  %i2443 = getelementptr inbounds i8, ptr %i2418, i64 %i2442
  %i2444 = load i8, ptr %i2443, align 1
  %i2445 = zext i8 %i2444 to i32
  %i2446 = zext i16 %i2441 to i64
  %i2447 = getelementptr inbounds i32, ptr %i2426, i64 %i2446
  %i2448 = load i32, ptr %i2447, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2445, i32 noundef %i2448)
  %i2449 = add nsw i32 %.224, 2
  %i2450 = sext i32 %i2449 to i64
  %i2451 = getelementptr inbounds i16, ptr %i55, i64 %i2450
  %i2452 = load i16, ptr %i2451, align 2
  %i2453 = zext i16 %i2452 to i64
  %i2454 = getelementptr inbounds i8, ptr %i2418, i64 %i2453
  %i2455 = load i8, ptr %i2454, align 1
  %i2456 = zext i8 %i2455 to i32
  %i2457 = zext i16 %i2452 to i64
  %i2458 = getelementptr inbounds i32, ptr %i2426, i64 %i2457
  %i2459 = load i32, ptr %i2458, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2456, i32 noundef %i2459)
  %i2460 = add nsw i32 %.224, 3
  %i2461 = sext i32 %i2460 to i64
  %i2462 = getelementptr inbounds i16, ptr %i55, i64 %i2461
  %i2463 = load i16, ptr %i2462, align 2
  %i2464 = zext i16 %i2463 to i64
  %i2465 = getelementptr inbounds i8, ptr %i2418, i64 %i2464
  %i2466 = load i8, ptr %i2465, align 1
  %i2467 = zext i8 %i2466 to i32
  %i2468 = zext i16 %i2463 to i64
  %i2469 = getelementptr inbounds i32, ptr %i2426, i64 %i2468
  %i2470 = load i32, ptr %i2469, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2467, i32 noundef %i2470)
  %i2471 = add nsw i32 %.224, 4
  %i2472 = sext i32 %i2471 to i64
  %i2473 = getelementptr inbounds i16, ptr %i55, i64 %i2472
  %i2474 = load i16, ptr %i2473, align 2
  %i2475 = zext i16 %i2474 to i64
  %i2476 = getelementptr inbounds i8, ptr %i2418, i64 %i2475
  %i2477 = load i8, ptr %i2476, align 1
  %i2478 = zext i8 %i2477 to i32
  %i2479 = zext i16 %i2474 to i64
  %i2480 = getelementptr inbounds i32, ptr %i2426, i64 %i2479
  %i2481 = load i32, ptr %i2480, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2478, i32 noundef %i2481)
  %i2482 = add nsw i32 %.224, 5
  %i2483 = sext i32 %i2482 to i64
  %i2484 = getelementptr inbounds i16, ptr %i55, i64 %i2483
  %i2485 = load i16, ptr %i2484, align 2
  %i2486 = zext i16 %i2485 to i64
  %i2487 = getelementptr inbounds i8, ptr %i2418, i64 %i2486
  %i2488 = load i8, ptr %i2487, align 1
  %i2489 = zext i8 %i2488 to i32
  %i2490 = zext i16 %i2485 to i64
  %i2491 = getelementptr inbounds i32, ptr %i2426, i64 %i2490
  %i2492 = load i32, ptr %i2491, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2489, i32 noundef %i2492)
  %i2493 = add nsw i32 %.224, 6
  %i2494 = sext i32 %i2493 to i64
  %i2495 = getelementptr inbounds i16, ptr %i55, i64 %i2494
  %i2496 = load i16, ptr %i2495, align 2
  %i2497 = zext i16 %i2496 to i64
  %i2498 = getelementptr inbounds i8, ptr %i2418, i64 %i2497
  %i2499 = load i8, ptr %i2498, align 1
  %i2500 = zext i8 %i2499 to i32
  %i2501 = zext i16 %i2496 to i64
  %i2502 = getelementptr inbounds i32, ptr %i2426, i64 %i2501
  %i2503 = load i32, ptr %i2502, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2500, i32 noundef %i2503)
  %i2504 = add nsw i32 %.224, 7
  %i2505 = sext i32 %i2504 to i64
  %i2506 = getelementptr inbounds i16, ptr %i55, i64 %i2505
  %i2507 = load i16, ptr %i2506, align 2
  %i2508 = zext i16 %i2507 to i64
  %i2509 = getelementptr inbounds i8, ptr %i2418, i64 %i2508
  %i2510 = load i8, ptr %i2509, align 1
  %i2511 = zext i8 %i2510 to i32
  %i2512 = zext i16 %i2507 to i64
  %i2513 = getelementptr inbounds i32, ptr %i2426, i64 %i2512
  %i2514 = load i32, ptr %i2513, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2511, i32 noundef %i2514)
  %i2515 = add nsw i32 %.224, 8
  %i2516 = sext i32 %i2515 to i64
  %i2517 = getelementptr inbounds i16, ptr %i55, i64 %i2516
  %i2518 = load i16, ptr %i2517, align 2
  %i2519 = zext i16 %i2518 to i64
  %i2520 = getelementptr inbounds i8, ptr %i2418, i64 %i2519
  %i2521 = load i8, ptr %i2520, align 1
  %i2522 = zext i8 %i2521 to i32
  %i2523 = zext i16 %i2518 to i64
  %i2524 = getelementptr inbounds i32, ptr %i2426, i64 %i2523
  %i2525 = load i32, ptr %i2524, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2522, i32 noundef %i2525)
  %i2526 = add nsw i32 %.224, 9
  %i2527 = sext i32 %i2526 to i64
  %i2528 = getelementptr inbounds i16, ptr %i55, i64 %i2527
  %i2529 = load i16, ptr %i2528, align 2
  %i2530 = zext i16 %i2529 to i64
  %i2531 = getelementptr inbounds i8, ptr %i2418, i64 %i2530
  %i2532 = load i8, ptr %i2531, align 1
  %i2533 = zext i8 %i2532 to i32
  %i2534 = zext i16 %i2529 to i64
  %i2535 = getelementptr inbounds i32, ptr %i2426, i64 %i2534
  %i2536 = load i32, ptr %i2535, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2533, i32 noundef %i2536)
  %i2537 = add nsw i32 %.224, 10
  %i2538 = sext i32 %i2537 to i64
  %i2539 = getelementptr inbounds i16, ptr %i55, i64 %i2538
  %i2540 = load i16, ptr %i2539, align 2
  %i2541 = zext i16 %i2540 to i64
  %i2542 = getelementptr inbounds i8, ptr %i2418, i64 %i2541
  %i2543 = load i8, ptr %i2542, align 1
  %i2544 = zext i8 %i2543 to i32
  %i2545 = zext i16 %i2540 to i64
  %i2546 = getelementptr inbounds i32, ptr %i2426, i64 %i2545
  %i2547 = load i32, ptr %i2546, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2544, i32 noundef %i2547)
  %i2548 = add nsw i32 %.224, 11
  %i2549 = sext i32 %i2548 to i64
  %i2550 = getelementptr inbounds i16, ptr %i55, i64 %i2549
  %i2551 = load i16, ptr %i2550, align 2
  %i2552 = zext i16 %i2551 to i64
  %i2553 = getelementptr inbounds i8, ptr %i2418, i64 %i2552
  %i2554 = load i8, ptr %i2553, align 1
  %i2555 = zext i8 %i2554 to i32
  %i2556 = zext i16 %i2551 to i64
  %i2557 = getelementptr inbounds i32, ptr %i2426, i64 %i2556
  %i2558 = load i32, ptr %i2557, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2555, i32 noundef %i2558)
  %i2559 = add nsw i32 %.224, 12
  %i2560 = sext i32 %i2559 to i64
  %i2561 = getelementptr inbounds i16, ptr %i55, i64 %i2560
  %i2562 = load i16, ptr %i2561, align 2
  %i2563 = zext i16 %i2562 to i64
  %i2564 = getelementptr inbounds i8, ptr %i2418, i64 %i2563
  %i2565 = load i8, ptr %i2564, align 1
  %i2566 = zext i8 %i2565 to i32
  %i2567 = zext i16 %i2562 to i64
  %i2568 = getelementptr inbounds i32, ptr %i2426, i64 %i2567
  %i2569 = load i32, ptr %i2568, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2566, i32 noundef %i2569)
  %i2570 = add nsw i32 %.224, 13
  %i2571 = sext i32 %i2570 to i64
  %i2572 = getelementptr inbounds i16, ptr %i55, i64 %i2571
  %i2573 = load i16, ptr %i2572, align 2
  %i2574 = zext i16 %i2573 to i64
  %i2575 = getelementptr inbounds i8, ptr %i2418, i64 %i2574
  %i2576 = load i8, ptr %i2575, align 1
  %i2577 = zext i8 %i2576 to i32
  %i2578 = zext i16 %i2573 to i64
  %i2579 = getelementptr inbounds i32, ptr %i2426, i64 %i2578
  %i2580 = load i32, ptr %i2579, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2577, i32 noundef %i2580)
  %i2581 = add nsw i32 %.224, 14
  %i2582 = sext i32 %i2581 to i64
  %i2583 = getelementptr inbounds i16, ptr %i55, i64 %i2582
  %i2584 = load i16, ptr %i2583, align 2
  %i2585 = zext i16 %i2584 to i64
  %i2586 = getelementptr inbounds i8, ptr %i2418, i64 %i2585
  %i2587 = load i8, ptr %i2586, align 1
  %i2588 = zext i8 %i2587 to i32
  %i2589 = zext i16 %i2584 to i64
  %i2590 = getelementptr inbounds i32, ptr %i2426, i64 %i2589
  %i2591 = load i32, ptr %i2590, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2588, i32 noundef %i2591)
  %i2592 = add nsw i32 %.224, 15
  %i2593 = sext i32 %i2592 to i64
  %i2594 = getelementptr inbounds i16, ptr %i55, i64 %i2593
  %i2595 = load i16, ptr %i2594, align 2
  %i2596 = zext i16 %i2595 to i64
  %i2597 = getelementptr inbounds i8, ptr %i2418, i64 %i2596
  %i2598 = load i8, ptr %i2597, align 1
  %i2599 = zext i8 %i2598 to i32
  %i2600 = zext i16 %i2595 to i64
  %i2601 = getelementptr inbounds i32, ptr %i2426, i64 %i2600
  %i2602 = load i32, ptr %i2601, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2599, i32 noundef %i2602)
  %i2603 = add nsw i32 %.224, 16
  %i2604 = sext i32 %i2603 to i64
  %i2605 = getelementptr inbounds i16, ptr %i55, i64 %i2604
  %i2606 = load i16, ptr %i2605, align 2
  %i2607 = zext i16 %i2606 to i64
  %i2608 = getelementptr inbounds i8, ptr %i2418, i64 %i2607
  %i2609 = load i8, ptr %i2608, align 1
  %i2610 = zext i8 %i2609 to i32
  %i2611 = zext i16 %i2606 to i64
  %i2612 = getelementptr inbounds i32, ptr %i2426, i64 %i2611
  %i2613 = load i32, ptr %i2612, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2610, i32 noundef %i2613)
  %i2614 = add nsw i32 %.224, 17
  %i2615 = sext i32 %i2614 to i64
  %i2616 = getelementptr inbounds i16, ptr %i55, i64 %i2615
  %i2617 = load i16, ptr %i2616, align 2
  %i2618 = zext i16 %i2617 to i64
  %i2619 = getelementptr inbounds i8, ptr %i2418, i64 %i2618
  %i2620 = load i8, ptr %i2619, align 1
  %i2621 = zext i8 %i2620 to i32
  %i2622 = zext i16 %i2617 to i64
  %i2623 = getelementptr inbounds i32, ptr %i2426, i64 %i2622
  %i2624 = load i32, ptr %i2623, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2621, i32 noundef %i2624)
  %i2625 = add nsw i32 %.224, 18
  %i2626 = sext i32 %i2625 to i64
  %i2627 = getelementptr inbounds i16, ptr %i55, i64 %i2626
  %i2628 = load i16, ptr %i2627, align 2
  %i2629 = zext i16 %i2628 to i64
  %i2630 = getelementptr inbounds i8, ptr %i2418, i64 %i2629
  %i2631 = load i8, ptr %i2630, align 1
  %i2632 = zext i8 %i2631 to i32
  %i2633 = zext i16 %i2628 to i64
  %i2634 = getelementptr inbounds i32, ptr %i2426, i64 %i2633
  %i2635 = load i32, ptr %i2634, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2632, i32 noundef %i2635)
  %i2636 = add nsw i32 %.224, 19
  %i2637 = sext i32 %i2636 to i64
  %i2638 = getelementptr inbounds i16, ptr %i55, i64 %i2637
  %i2639 = load i16, ptr %i2638, align 2
  %i2640 = zext i16 %i2639 to i64
  %i2641 = getelementptr inbounds i8, ptr %i2418, i64 %i2640
  %i2642 = load i8, ptr %i2641, align 1
  %i2643 = zext i8 %i2642 to i32
  %i2644 = zext i16 %i2639 to i64
  %i2645 = getelementptr inbounds i32, ptr %i2426, i64 %i2644
  %i2646 = load i32, ptr %i2645, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2643, i32 noundef %i2646)
  %i2647 = add nsw i32 %.224, 20
  %i2648 = sext i32 %i2647 to i64
  %i2649 = getelementptr inbounds i16, ptr %i55, i64 %i2648
  %i2650 = load i16, ptr %i2649, align 2
  %i2651 = zext i16 %i2650 to i64
  %i2652 = getelementptr inbounds i8, ptr %i2418, i64 %i2651
  %i2653 = load i8, ptr %i2652, align 1
  %i2654 = zext i8 %i2653 to i32
  %i2655 = zext i16 %i2650 to i64
  %i2656 = getelementptr inbounds i32, ptr %i2426, i64 %i2655
  %i2657 = load i32, ptr %i2656, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2654, i32 noundef %i2657)
  %i2658 = add nsw i32 %.224, 21
  %i2659 = sext i32 %i2658 to i64
  %i2660 = getelementptr inbounds i16, ptr %i55, i64 %i2659
  %i2661 = load i16, ptr %i2660, align 2
  %i2662 = zext i16 %i2661 to i64
  %i2663 = getelementptr inbounds i8, ptr %i2418, i64 %i2662
  %i2664 = load i8, ptr %i2663, align 1
  %i2665 = zext i8 %i2664 to i32
  %i2666 = zext i16 %i2661 to i64
  %i2667 = getelementptr inbounds i32, ptr %i2426, i64 %i2666
  %i2668 = load i32, ptr %i2667, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2665, i32 noundef %i2668)
  %i2669 = add nsw i32 %.224, 22
  %i2670 = sext i32 %i2669 to i64
  %i2671 = getelementptr inbounds i16, ptr %i55, i64 %i2670
  %i2672 = load i16, ptr %i2671, align 2
  %i2673 = zext i16 %i2672 to i64
  %i2674 = getelementptr inbounds i8, ptr %i2418, i64 %i2673
  %i2675 = load i8, ptr %i2674, align 1
  %i2676 = zext i8 %i2675 to i32
  %i2677 = zext i16 %i2672 to i64
  %i2678 = getelementptr inbounds i32, ptr %i2426, i64 %i2677
  %i2679 = load i32, ptr %i2678, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2676, i32 noundef %i2679)
  %i2680 = add nsw i32 %.224, 23
  %i2681 = sext i32 %i2680 to i64
  %i2682 = getelementptr inbounds i16, ptr %i55, i64 %i2681
  %i2683 = load i16, ptr %i2682, align 2
  %i2684 = zext i16 %i2683 to i64
  %i2685 = getelementptr inbounds i8, ptr %i2418, i64 %i2684
  %i2686 = load i8, ptr %i2685, align 1
  %i2687 = zext i8 %i2686 to i32
  %i2688 = zext i16 %i2683 to i64
  %i2689 = getelementptr inbounds i32, ptr %i2426, i64 %i2688
  %i2690 = load i32, ptr %i2689, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2687, i32 noundef %i2690)
  %i2691 = add nsw i32 %.224, 24
  %i2692 = sext i32 %i2691 to i64
  %i2693 = getelementptr inbounds i16, ptr %i55, i64 %i2692
  %i2694 = load i16, ptr %i2693, align 2
  %i2695 = zext i16 %i2694 to i64
  %i2696 = getelementptr inbounds i8, ptr %i2418, i64 %i2695
  %i2697 = load i8, ptr %i2696, align 1
  %i2698 = zext i8 %i2697 to i32
  %i2699 = zext i16 %i2694 to i64
  %i2700 = getelementptr inbounds i32, ptr %i2426, i64 %i2699
  %i2701 = load i32, ptr %i2700, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2698, i32 noundef %i2701)
  %i2702 = add nsw i32 %.224, 25
  %i2703 = sext i32 %i2702 to i64
  %i2704 = getelementptr inbounds i16, ptr %i55, i64 %i2703
  %i2705 = load i16, ptr %i2704, align 2
  %i2706 = zext i16 %i2705 to i64
  %i2707 = getelementptr inbounds i8, ptr %i2418, i64 %i2706
  %i2708 = load i8, ptr %i2707, align 1
  %i2709 = zext i8 %i2708 to i32
  %i2710 = zext i16 %i2705 to i64
  %i2711 = getelementptr inbounds i32, ptr %i2426, i64 %i2710
  %i2712 = load i32, ptr %i2711, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2709, i32 noundef %i2712)
  %i2713 = add nsw i32 %.224, 26
  %i2714 = sext i32 %i2713 to i64
  %i2715 = getelementptr inbounds i16, ptr %i55, i64 %i2714
  %i2716 = load i16, ptr %i2715, align 2
  %i2717 = zext i16 %i2716 to i64
  %i2718 = getelementptr inbounds i8, ptr %i2418, i64 %i2717
  %i2719 = load i8, ptr %i2718, align 1
  %i2720 = zext i8 %i2719 to i32
  %i2721 = zext i16 %i2716 to i64
  %i2722 = getelementptr inbounds i32, ptr %i2426, i64 %i2721
  %i2723 = load i32, ptr %i2722, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2720, i32 noundef %i2723)
  %i2724 = add nsw i32 %.224, 27
  %i2725 = sext i32 %i2724 to i64
  %i2726 = getelementptr inbounds i16, ptr %i55, i64 %i2725
  %i2727 = load i16, ptr %i2726, align 2
  %i2728 = zext i16 %i2727 to i64
  %i2729 = getelementptr inbounds i8, ptr %i2418, i64 %i2728
  %i2730 = load i8, ptr %i2729, align 1
  %i2731 = zext i8 %i2730 to i32
  %i2732 = zext i16 %i2727 to i64
  %i2733 = getelementptr inbounds i32, ptr %i2426, i64 %i2732
  %i2734 = load i32, ptr %i2733, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2731, i32 noundef %i2734)
  %i2735 = add nsw i32 %.224, 28
  %i2736 = sext i32 %i2735 to i64
  %i2737 = getelementptr inbounds i16, ptr %i55, i64 %i2736
  %i2738 = load i16, ptr %i2737, align 2
  %i2739 = zext i16 %i2738 to i64
  %i2740 = getelementptr inbounds i8, ptr %i2418, i64 %i2739
  %i2741 = load i8, ptr %i2740, align 1
  %i2742 = zext i8 %i2741 to i32
  %i2743 = zext i16 %i2738 to i64
  %i2744 = getelementptr inbounds i32, ptr %i2426, i64 %i2743
  %i2745 = load i32, ptr %i2744, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2742, i32 noundef %i2745)
  %i2746 = add nsw i32 %.224, 29
  %i2747 = sext i32 %i2746 to i64
  %i2748 = getelementptr inbounds i16, ptr %i55, i64 %i2747
  %i2749 = load i16, ptr %i2748, align 2
  %i2750 = zext i16 %i2749 to i64
  %i2751 = getelementptr inbounds i8, ptr %i2418, i64 %i2750
  %i2752 = load i8, ptr %i2751, align 1
  %i2753 = zext i8 %i2752 to i32
  %i2754 = zext i16 %i2749 to i64
  %i2755 = getelementptr inbounds i32, ptr %i2426, i64 %i2754
  %i2756 = load i32, ptr %i2755, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2753, i32 noundef %i2756)
  %i2757 = add nsw i32 %.224, 30
  %i2758 = sext i32 %i2757 to i64
  %i2759 = getelementptr inbounds i16, ptr %i55, i64 %i2758
  %i2760 = load i16, ptr %i2759, align 2
  %i2761 = zext i16 %i2760 to i64
  %i2762 = getelementptr inbounds i8, ptr %i2418, i64 %i2761
  %i2763 = load i8, ptr %i2762, align 1
  %i2764 = zext i8 %i2763 to i32
  %i2765 = zext i16 %i2760 to i64
  %i2766 = getelementptr inbounds i32, ptr %i2426, i64 %i2765
  %i2767 = load i32, ptr %i2766, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2764, i32 noundef %i2767)
  %i2768 = add nsw i32 %.224, 31
  %i2769 = sext i32 %i2768 to i64
  %i2770 = getelementptr inbounds i16, ptr %i55, i64 %i2769
  %i2771 = load i16, ptr %i2770, align 2
  %i2772 = zext i16 %i2771 to i64
  %i2773 = getelementptr inbounds i8, ptr %i2418, i64 %i2772
  %i2774 = load i8, ptr %i2773, align 1
  %i2775 = zext i8 %i2774 to i32
  %i2776 = zext i16 %i2771 to i64
  %i2777 = getelementptr inbounds i32, ptr %i2426, i64 %i2776
  %i2778 = load i32, ptr %i2777, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2775, i32 noundef %i2778)
  %i2779 = add nsw i32 %.224, 32
  %i2780 = sext i32 %i2779 to i64
  %i2781 = getelementptr inbounds i16, ptr %i55, i64 %i2780
  %i2782 = load i16, ptr %i2781, align 2
  %i2783 = zext i16 %i2782 to i64
  %i2784 = getelementptr inbounds i8, ptr %i2418, i64 %i2783
  %i2785 = load i8, ptr %i2784, align 1
  %i2786 = zext i8 %i2785 to i32
  %i2787 = zext i16 %i2782 to i64
  %i2788 = getelementptr inbounds i32, ptr %i2426, i64 %i2787
  %i2789 = load i32, ptr %i2788, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2786, i32 noundef %i2789)
  %i2790 = add nsw i32 %.224, 33
  %i2791 = sext i32 %i2790 to i64
  %i2792 = getelementptr inbounds i16, ptr %i55, i64 %i2791
  %i2793 = load i16, ptr %i2792, align 2
  %i2794 = zext i16 %i2793 to i64
  %i2795 = getelementptr inbounds i8, ptr %i2418, i64 %i2794
  %i2796 = load i8, ptr %i2795, align 1
  %i2797 = zext i8 %i2796 to i32
  %i2798 = zext i16 %i2793 to i64
  %i2799 = getelementptr inbounds i32, ptr %i2426, i64 %i2798
  %i2800 = load i32, ptr %i2799, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2797, i32 noundef %i2800)
  %i2801 = add nsw i32 %.224, 34
  %i2802 = sext i32 %i2801 to i64
  %i2803 = getelementptr inbounds i16, ptr %i55, i64 %i2802
  %i2804 = load i16, ptr %i2803, align 2
  %i2805 = zext i16 %i2804 to i64
  %i2806 = getelementptr inbounds i8, ptr %i2418, i64 %i2805
  %i2807 = load i8, ptr %i2806, align 1
  %i2808 = zext i8 %i2807 to i32
  %i2809 = zext i16 %i2804 to i64
  %i2810 = getelementptr inbounds i32, ptr %i2426, i64 %i2809
  %i2811 = load i32, ptr %i2810, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2808, i32 noundef %i2811)
  %i2812 = add nsw i32 %.224, 35
  %i2813 = sext i32 %i2812 to i64
  %i2814 = getelementptr inbounds i16, ptr %i55, i64 %i2813
  %i2815 = load i16, ptr %i2814, align 2
  %i2816 = zext i16 %i2815 to i64
  %i2817 = getelementptr inbounds i8, ptr %i2418, i64 %i2816
  %i2818 = load i8, ptr %i2817, align 1
  %i2819 = zext i8 %i2818 to i32
  %i2820 = zext i16 %i2815 to i64
  %i2821 = getelementptr inbounds i32, ptr %i2426, i64 %i2820
  %i2822 = load i32, ptr %i2821, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2819, i32 noundef %i2822)
  %i2823 = add nsw i32 %.224, 36
  %i2824 = sext i32 %i2823 to i64
  %i2825 = getelementptr inbounds i16, ptr %i55, i64 %i2824
  %i2826 = load i16, ptr %i2825, align 2
  %i2827 = zext i16 %i2826 to i64
  %i2828 = getelementptr inbounds i8, ptr %i2418, i64 %i2827
  %i2829 = load i8, ptr %i2828, align 1
  %i2830 = zext i8 %i2829 to i32
  %i2831 = zext i16 %i2826 to i64
  %i2832 = getelementptr inbounds i32, ptr %i2426, i64 %i2831
  %i2833 = load i32, ptr %i2832, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2830, i32 noundef %i2833)
  %i2834 = add nsw i32 %.224, 37
  %i2835 = sext i32 %i2834 to i64
  %i2836 = getelementptr inbounds i16, ptr %i55, i64 %i2835
  %i2837 = load i16, ptr %i2836, align 2
  %i2838 = zext i16 %i2837 to i64
  %i2839 = getelementptr inbounds i8, ptr %i2418, i64 %i2838
  %i2840 = load i8, ptr %i2839, align 1
  %i2841 = zext i8 %i2840 to i32
  %i2842 = zext i16 %i2837 to i64
  %i2843 = getelementptr inbounds i32, ptr %i2426, i64 %i2842
  %i2844 = load i32, ptr %i2843, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2841, i32 noundef %i2844)
  %i2845 = add nsw i32 %.224, 38
  %i2846 = sext i32 %i2845 to i64
  %i2847 = getelementptr inbounds i16, ptr %i55, i64 %i2846
  %i2848 = load i16, ptr %i2847, align 2
  %i2849 = zext i16 %i2848 to i64
  %i2850 = getelementptr inbounds i8, ptr %i2418, i64 %i2849
  %i2851 = load i8, ptr %i2850, align 1
  %i2852 = zext i8 %i2851 to i32
  %i2853 = zext i16 %i2848 to i64
  %i2854 = getelementptr inbounds i32, ptr %i2426, i64 %i2853
  %i2855 = load i32, ptr %i2854, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2852, i32 noundef %i2855)
  %i2856 = add nsw i32 %.224, 39
  %i2857 = sext i32 %i2856 to i64
  %i2858 = getelementptr inbounds i16, ptr %i55, i64 %i2857
  %i2859 = load i16, ptr %i2858, align 2
  %i2860 = zext i16 %i2859 to i64
  %i2861 = getelementptr inbounds i8, ptr %i2418, i64 %i2860
  %i2862 = load i8, ptr %i2861, align 1
  %i2863 = zext i8 %i2862 to i32
  %i2864 = zext i16 %i2859 to i64
  %i2865 = getelementptr inbounds i32, ptr %i2426, i64 %i2864
  %i2866 = load i32, ptr %i2865, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2863, i32 noundef %i2866)
  %i2867 = add nsw i32 %.224, 40
  %i2868 = sext i32 %i2867 to i64
  %i2869 = getelementptr inbounds i16, ptr %i55, i64 %i2868
  %i2870 = load i16, ptr %i2869, align 2
  %i2871 = zext i16 %i2870 to i64
  %i2872 = getelementptr inbounds i8, ptr %i2418, i64 %i2871
  %i2873 = load i8, ptr %i2872, align 1
  %i2874 = zext i8 %i2873 to i32
  %i2875 = zext i16 %i2870 to i64
  %i2876 = getelementptr inbounds i32, ptr %i2426, i64 %i2875
  %i2877 = load i32, ptr %i2876, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2874, i32 noundef %i2877)
  %i2878 = add nsw i32 %.224, 41
  %i2879 = sext i32 %i2878 to i64
  %i2880 = getelementptr inbounds i16, ptr %i55, i64 %i2879
  %i2881 = load i16, ptr %i2880, align 2
  %i2882 = zext i16 %i2881 to i64
  %i2883 = getelementptr inbounds i8, ptr %i2418, i64 %i2882
  %i2884 = load i8, ptr %i2883, align 1
  %i2885 = zext i8 %i2884 to i32
  %i2886 = zext i16 %i2881 to i64
  %i2887 = getelementptr inbounds i32, ptr %i2426, i64 %i2886
  %i2888 = load i32, ptr %i2887, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2885, i32 noundef %i2888)
  %i2889 = add nsw i32 %.224, 42
  %i2890 = sext i32 %i2889 to i64
  %i2891 = getelementptr inbounds i16, ptr %i55, i64 %i2890
  %i2892 = load i16, ptr %i2891, align 2
  %i2893 = zext i16 %i2892 to i64
  %i2894 = getelementptr inbounds i8, ptr %i2418, i64 %i2893
  %i2895 = load i8, ptr %i2894, align 1
  %i2896 = zext i8 %i2895 to i32
  %i2897 = zext i16 %i2892 to i64
  %i2898 = getelementptr inbounds i32, ptr %i2426, i64 %i2897
  %i2899 = load i32, ptr %i2898, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2896, i32 noundef %i2899)
  %i2900 = add nsw i32 %.224, 43
  %i2901 = sext i32 %i2900 to i64
  %i2902 = getelementptr inbounds i16, ptr %i55, i64 %i2901
  %i2903 = load i16, ptr %i2902, align 2
  %i2904 = zext i16 %i2903 to i64
  %i2905 = getelementptr inbounds i8, ptr %i2418, i64 %i2904
  %i2906 = load i8, ptr %i2905, align 1
  %i2907 = zext i8 %i2906 to i32
  %i2908 = zext i16 %i2903 to i64
  %i2909 = getelementptr inbounds i32, ptr %i2426, i64 %i2908
  %i2910 = load i32, ptr %i2909, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2907, i32 noundef %i2910)
  %i2911 = add nsw i32 %.224, 44
  %i2912 = sext i32 %i2911 to i64
  %i2913 = getelementptr inbounds i16, ptr %i55, i64 %i2912
  %i2914 = load i16, ptr %i2913, align 2
  %i2915 = zext i16 %i2914 to i64
  %i2916 = getelementptr inbounds i8, ptr %i2418, i64 %i2915
  %i2917 = load i8, ptr %i2916, align 1
  %i2918 = zext i8 %i2917 to i32
  %i2919 = zext i16 %i2914 to i64
  %i2920 = getelementptr inbounds i32, ptr %i2426, i64 %i2919
  %i2921 = load i32, ptr %i2920, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2918, i32 noundef %i2921)
  %i2922 = add nsw i32 %.224, 45
  %i2923 = sext i32 %i2922 to i64
  %i2924 = getelementptr inbounds i16, ptr %i55, i64 %i2923
  %i2925 = load i16, ptr %i2924, align 2
  %i2926 = zext i16 %i2925 to i64
  %i2927 = getelementptr inbounds i8, ptr %i2418, i64 %i2926
  %i2928 = load i8, ptr %i2927, align 1
  %i2929 = zext i8 %i2928 to i32
  %i2930 = zext i16 %i2925 to i64
  %i2931 = getelementptr inbounds i32, ptr %i2426, i64 %i2930
  %i2932 = load i32, ptr %i2931, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2929, i32 noundef %i2932)
  %i2933 = add nsw i32 %.224, 46
  %i2934 = sext i32 %i2933 to i64
  %i2935 = getelementptr inbounds i16, ptr %i55, i64 %i2934
  %i2936 = load i16, ptr %i2935, align 2
  %i2937 = zext i16 %i2936 to i64
  %i2938 = getelementptr inbounds i8, ptr %i2418, i64 %i2937
  %i2939 = load i8, ptr %i2938, align 1
  %i2940 = zext i8 %i2939 to i32
  %i2941 = zext i16 %i2936 to i64
  %i2942 = getelementptr inbounds i32, ptr %i2426, i64 %i2941
  %i2943 = load i32, ptr %i2942, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2940, i32 noundef %i2943)
  %i2944 = add nsw i32 %.224, 47
  %i2945 = sext i32 %i2944 to i64
  %i2946 = getelementptr inbounds i16, ptr %i55, i64 %i2945
  %i2947 = load i16, ptr %i2946, align 2
  %i2948 = zext i16 %i2947 to i64
  %i2949 = getelementptr inbounds i8, ptr %i2418, i64 %i2948
  %i2950 = load i8, ptr %i2949, align 1
  %i2951 = zext i8 %i2950 to i32
  %i2952 = zext i16 %i2947 to i64
  %i2953 = getelementptr inbounds i32, ptr %i2426, i64 %i2952
  %i2954 = load i32, ptr %i2953, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2951, i32 noundef %i2954)
  %i2955 = add nsw i32 %.224, 48
  %i2956 = sext i32 %i2955 to i64
  %i2957 = getelementptr inbounds i16, ptr %i55, i64 %i2956
  %i2958 = load i16, ptr %i2957, align 2
  %i2959 = zext i16 %i2958 to i64
  %i2960 = getelementptr inbounds i8, ptr %i2418, i64 %i2959
  %i2961 = load i8, ptr %i2960, align 1
  %i2962 = zext i8 %i2961 to i32
  %i2963 = zext i16 %i2958 to i64
  %i2964 = getelementptr inbounds i32, ptr %i2426, i64 %i2963
  %i2965 = load i32, ptr %i2964, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2962, i32 noundef %i2965)
  %i2966 = add nsw i32 %.224, 49
  %i2967 = sext i32 %i2966 to i64
  %i2968 = getelementptr inbounds i16, ptr %i55, i64 %i2967
  %i2969 = load i16, ptr %i2968, align 2
  %i2970 = zext i16 %i2969 to i64
  %i2971 = getelementptr inbounds i8, ptr %i2418, i64 %i2970
  %i2972 = load i8, ptr %i2971, align 1
  %i2973 = zext i8 %i2972 to i32
  %i2974 = zext i16 %i2969 to i64
  %i2975 = getelementptr inbounds i32, ptr %i2426, i64 %i2974
  %i2976 = load i32, ptr %i2975, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2973, i32 noundef %i2976)
  br label %bb3011

bb2977:                                           ; preds = %bb2406, %bb2404
  br label %bb2978

bb2978:                                           ; preds = %bb2980, %bb2977
  %.10 = phi i32 [ %.224, %bb2977 ], [ %i3009, %bb2980 ]
  %i2979 = icmp sle i32 %.10, %.328
  br i1 %i2979, label %bb2980, label %bb3011

bb2980:                                           ; preds = %bb2978
  %i2981 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 35
  %i2982 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 33
  %i2983 = sext i32 %.042 to i64
  %i2984 = getelementptr inbounds [18002 x i8], ptr %i2982, i64 0, i64 %i2983
  %i2985 = load i8, ptr %i2984, align 1
  %i2986 = zext i8 %i2985 to i64
  %i2987 = getelementptr inbounds [6 x [258 x i8]], ptr %i2981, i64 0, i64 %i2986
  %i2988 = sext i32 %.10 to i64
  %i2989 = getelementptr inbounds i16, ptr %i55, i64 %i2988
  %i2990 = load i16, ptr %i2989, align 2
  %i2991 = zext i16 %i2990 to i64
  %i2992 = getelementptr inbounds [258 x i8], ptr %i2987, i64 0, i64 %i2991
  %i2993 = load i8, ptr %i2992, align 1
  %i2994 = zext i8 %i2993 to i32
  %i2995 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 36
  %i2996 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 33
  %i2997 = sext i32 %.042 to i64
  %i2998 = getelementptr inbounds [18002 x i8], ptr %i2996, i64 0, i64 %i2997
  %i2999 = load i8, ptr %i2998, align 1
  %i3000 = zext i8 %i2999 to i64
  %i3001 = getelementptr inbounds [6 x [258 x i32]], ptr %i2995, i64 0, i64 %i3000
  %i3002 = sext i32 %.10 to i64
  %i3003 = getelementptr inbounds i16, ptr %i55, i64 %i3002
  %i3004 = load i16, ptr %i3003, align 2
  %i3005 = zext i16 %i3004 to i64
  %i3006 = getelementptr inbounds [258 x i32], ptr %i3001, i64 0, i64 %i3005
  %i3007 = load i32, ptr %i3006, align 4
  call void @bsW(ptr noundef %arg, i32 noundef %i2994, i32 noundef %i3007)
  %i3009 = add nsw i32 %.10, 1
  br label %bb2978, !llvm.loop !45

bb3011:                                           ; preds = %bb2978, %bb2410
  %i3012 = add nsw i32 %.328, 1
  %i3013 = add nsw i32 %.042, 1
  br label %bb2381

bb3014:                                           ; preds = %bb2381
  %i3015 = icmp eq i32 %.042, %.035
  br i1 %i3015, label %bb3017, label %bb3016

bb3016:                                           ; preds = %bb3014
  call void @BZ2_bz__AssertH__fail(i32 noundef 3007)
  br label %bb3017

bb3017:                                           ; preds = %bb3016, %bb3014
  %i3018 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 28
  %i3019 = load i32, ptr %i3018, align 8
  %i3020 = icmp sge i32 %i3019, 3
  br i1 %i3020, label %bb3021, label %bb3027

bb3021:                                           ; preds = %bb3017
  %i3022 = load ptr, ptr @stderr, align 8
  %i3023 = getelementptr inbounds %struct.EState, ptr %arg, i32 0, i32 19
  %i3024 = load i32, ptr %i3023, align 4
  %i3025 = sub nsw i32 %i3024, %i2380
  %i3026 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i3022, ptr noundef @.str.10, i32 noundef %i3025) #3
  br label %bb3027

bb3027:                                           ; preds = %bb3021, %bb3017
  ret void
}

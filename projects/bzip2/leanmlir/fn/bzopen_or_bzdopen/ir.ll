; bzopen_or_bzdopen (bzlib.c:1385-1454), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg


@.str = private unnamed_addr constant [413 x i8] c"\0A\0Abzip2/libbzip2: internal error number %d.\0AThis is a bug in bzip2/libbzip2, %s.\0APlease report it to: bzip2-devel@sourceware.org.  If this happened\0Awhen you were using some program which uses libbzip2 as a\0Acomponent, you should also report this bug to the author(s)\0Aof that program.  Please make an effort to report this bug;\0Atimely and accurate bug reports eventually lead to higher\0Aquality software.  Thanks.\0A\0A\00", align 1
@.str.6 = private unnamed_addr constant [2 x i8] c"w\00", align 1
@.str.7 = private unnamed_addr constant [2 x i8] c"r\00", align 1
@.str.8 = private unnamed_addr constant [2 x i8] c"b\00", align 1
@.str.9 = private unnamed_addr constant [1 x i8] zeroinitializer, align 1
@stdin = external global ptr, align 8
@stdout = external global ptr, align 8

define internal ptr @bzopen_or_bzdopen(ptr noundef %arg, i32 noundef %arg10, ptr noundef %arg11, i32 noundef %arg12) #0 {
bb:
  %i = alloca i32, align 4
  %i13 = alloca [5000 x i8], align 16
  %i14 = alloca [10 x i8], align 1
  call void @llvm.memset.p0.i64(ptr align 1 %i14, i8 0, i64 10, i1 false)
  %i15 = icmp eq ptr %arg11, null
  br i1 %i15, label %bb102, label %bb18

bb18:                                             ; preds = %bb, %bb43
  %.08 = phi i32 [ %.19, %bb43 ], [ 0, %bb ]
  %.06 = phi i32 [ %.2, %bb43 ], [ 9, %bb ]
  %.03 = phi ptr [ %i44, %bb43 ], [ %arg11, %bb ]
  %.01 = phi i32 [ %.1, %bb43 ], [ 0, %bb ]
  %i19 = load i8, ptr %.03, align 1
  %i20 = icmp ne i8 %i19, 0
  br i1 %i20, label %bb21, label %bb45

bb21:                                             ; preds = %bb18
  %i22 = load i8, ptr %.03, align 1
  %i23 = sext i8 %i22 to i32
  switch i32 %i23, label %bb27 [
    i32 114, label %bb43
    i32 119, label %bb25
    i32 115, label %bb26
  ]

bb25:                                             ; preds = %bb21
  br label %bb43

bb26:                                             ; preds = %bb21
  br label %bb43

bb27:                                             ; preds = %bb21
  %i28 = call ptr @__ctype_b_loc() #11
  %i29 = load ptr, ptr %i28, align 8
  %i30 = load i8, ptr %.03, align 1
  %i31 = zext i8 %i30 to i32
  %i32 = sext i32 %i31 to i64
  %i33 = getelementptr inbounds i16, ptr %i29, i64 %i32
  %i34 = load i16, ptr %i33, align 2
  %i35 = zext i16 %i34 to i32
  %i36 = and i32 %i35, 2048
  %i37 = icmp ne i32 %i36, 0
  br i1 %i37, label %bb38, label %bb43

bb38:                                             ; preds = %bb27
  %i39 = load i8, ptr %.03, align 1
  %i40 = sext i8 %i39 to i32
  %i41 = sub nsw i32 %i40, 48
  br label %bb43

bb43:                                             ; preds = %bb27, %bb38, %bb21, %bb26, %bb25
  %.19 = phi i32 [ %.08, %bb26 ], [ 1, %bb25 ], [ 0, %bb21 ], [ %.08, %bb38 ], [ %.08, %bb27 ]
  %.2 = phi i32 [ %.06, %bb26 ], [ %.06, %bb25 ], [ %.06, %bb21 ], [ %i41, %bb38 ], [ %.06, %bb27 ]
  %.1 = phi i32 [ 1, %bb26 ], [ %.01, %bb25 ], [ %.01, %bb21 ], [ %.01, %bb38 ], [ %.01, %bb27 ]
  %i44 = getelementptr inbounds i8, ptr %.03, i32 1
  br label %bb18, !llvm.loop !10

bb45:                                             ; preds = %bb18
  %i46 = getelementptr inbounds [10 x i8], ptr %i14, i64 0, i64 0
  %i47 = icmp ne i32 %.08, 0
  %i48 = zext i1 %i47 to i64
  %i49 = select i1 %i47, ptr @.str.6, ptr @.str.7
  %i50 = call ptr @strcat(ptr noundef %i46, ptr noundef %i49) #8
  %i51 = getelementptr inbounds [10 x i8], ptr %i14, i64 0, i64 0
  %i52 = call ptr @strcat(ptr noundef %i51, ptr noundef @.str.8) #8
  %i53 = icmp eq i32 %arg12, 0
  br i1 %i53, label %bb54, label %bb71

bb54:                                             ; preds = %bb45
  %i55 = icmp eq ptr %arg, null
  br i1 %i55, label %bb59, label %bb56

bb56:                                             ; preds = %bb54
  %i57 = call i32 @strcmp(ptr noundef %arg, ptr noundef @.str.9) #12
  %i58 = icmp eq i32 %i57, 0
  br i1 %i58, label %bb59, label %bb67

bb59:                                             ; preds = %bb56, %bb54
  %i60 = icmp ne i32 %.08, 0
  %i62 = load ptr, ptr @stdout, align 8
  %i64 = load ptr, ptr @stdin, align 8
  %i66 = select i1 %i60, ptr %i62, ptr %i64
  br label %bb74

bb67:                                             ; preds = %bb56
  %i68 = getelementptr inbounds [10 x i8], ptr %i14, i64 0, i64 0
  %i69 = call noalias ptr @fopen(ptr noundef %arg, ptr noundef %i68)
  br label %bb74

bb71:                                             ; preds = %bb45
  %i72 = getelementptr inbounds [10 x i8], ptr %i14, i64 0, i64 0
  %i73 = call noalias ptr @fdopen(i32 noundef %arg10, ptr noundef %i72) #8
  br label %bb74

bb74:                                             ; preds = %bb59, %bb67, %bb71
  %.15 = phi ptr [ %i73, %bb71 ], [ %i66, %bb59 ], [ %i69, %bb67 ]
  %i75 = icmp eq ptr %.15, null
  br i1 %i75, label %bb102, label %bb77

bb77:                                             ; preds = %bb74
  %i78 = icmp ne i32 %.08, 0
  br i1 %i78, label %bb79, label %bb87

bb79:                                             ; preds = %bb77
  %i80 = icmp slt i32 %.06, 1
  %spec.select = select i1 %i80, i32 1, i32 %.06
  %i83 = icmp sgt i32 %spec.select, 9
  %.4 = select i1 %i83, i32 9, i32 %spec.select
  %i86 = call ptr @BZ2_bzWriteOpen(ptr noundef %i, ptr noundef %.15, i32 noundef %.4, i32 noundef 0, i32 noundef 30)
  br label %bb90

bb87:                                             ; preds = %bb77
  %i88 = getelementptr inbounds [5000 x i8], ptr %i13, i64 0, i64 0
  %i89 = call ptr @BZ2_bzReadOpen(ptr noundef %i, ptr noundef %.15, i32 noundef 0, i32 noundef %.01, ptr noundef %i88, i32 noundef 0)
  br label %bb90

bb90:                                             ; preds = %bb87, %bb79
  %.02 = phi ptr [ %i86, %bb79 ], [ %i89, %bb87 ]
  %i91 = icmp eq ptr %.02, null
  br i1 %i91, label %bb92, label %bb102

bb92:                                             ; preds = %bb90
  %i93 = load ptr, ptr @stdin, align 8
  %i94 = icmp ne ptr %.15, %i93
  %i96 = load ptr, ptr @stdout, align 8
  %i97 = icmp ne ptr %.15, %i96
  %or.cond = select i1 %i94, i1 %i97, i1 false
  br i1 %or.cond, label %bb98, label %bb102

bb98:                                             ; preds = %bb92
  %i99 = call i32 @fclose(ptr noundef %.15)
  br label %bb102

bb102:                                            ; preds = %bb90, %bb92, %bb98, %bb74, %bb
  %.0 = phi ptr [ null, %bb ], [ null, %bb74 ], [ null, %bb98 ], [ null, %bb92 ], [ %.02, %bb90 ]
  ret ptr %.0
}

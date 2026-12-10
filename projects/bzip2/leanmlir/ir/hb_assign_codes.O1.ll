define dso_local void @BZ2_hbAssignCodes(ptr noundef writeonly captures(none) %0, ptr noundef readonly captures(none) %1, i32 noundef %2, i32 noundef %3, i32 noundef %4) local_unnamed_addr #3 {
  %6 = icmp sgt i32 %2, %3
  br i1 %6, label %32, label %7

7:                                                ; preds = %5
  %8 = icmp sgt i32 %4, 0
  %9 = zext nneg i32 %4 to i64
  br label %10

10:                                               ; preds = %7, %27
  %11 = phi i32 [ 0, %7 ], [ %29, %27 ]
  %12 = phi i32 [ %2, %7 ], [ %30, %27 ]
  br i1 %8, label %13, label %27

13:                                               ; preds = %10, %23
  %14 = phi i64 [ %25, %23 ], [ 0, %10 ]
  %15 = phi i32 [ %24, %23 ], [ %11, %10 ]
  %16 = getelementptr inbounds nuw i8, ptr %1, i64 %14
  %17 = load i8, ptr %16, align 1, !tbaa !19
  %18 = zext i8 %17 to i32
  %19 = icmp eq i32 %12, %18
  br i1 %19, label %20, label %23

20:                                               ; preds = %13
  %21 = getelementptr inbounds nuw [4 x i8], ptr %0, i64 %14
  store i32 %15, ptr %21, align 4, !tbaa !4
  %22 = add nsw i32 %15, 1
  br label %23

23:                                               ; preds = %13, %20
  %24 = phi i32 [ %22, %20 ], [ %15, %13 ]
  %25 = add nuw nsw i64 %14, 1
  %26 = icmp eq i64 %25, %9
  br i1 %26, label %27, label %13, !llvm.loop !22

27:                                               ; preds = %23, %10
  %28 = phi i32 [ %11, %10 ], [ %24, %23 ]
  %29 = shl i32 %28, 1
  %30 = add i32 %12, 1
  %31 = icmp eq i32 %12, %3
  br i1 %31, label %32, label %10, !llvm.loop !23

32:                                               ; preds = %27, %5
  ret void
}

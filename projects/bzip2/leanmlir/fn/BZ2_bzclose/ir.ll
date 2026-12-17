; BZ2_bzclose (bzlib.c:1517-1535), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.bzFile = type { ptr, [5000 x i8], i32, i8, %struct.bz_stream, i32, i8 }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }

@stdin = external global ptr, align 8
@stdout = external global ptr, align 8

define dso_local void @BZ2_bzclose(ptr noundef %arg) #0 {
bb:
  %i = alloca i32, align 4
  %i1 = icmp eq ptr %arg, null
  br i1 %i1, label %bb23, label %bb3

bb3:                                              ; preds = %bb
  %i4 = getelementptr inbounds %struct.bzFile, ptr %arg, i32 0, i32 0
  %i5 = load ptr, ptr %i4, align 8
  %i6 = getelementptr inbounds %struct.bzFile, ptr %arg, i32 0, i32 3
  %i7 = load i8, ptr %i6, align 4
  %i8 = icmp ne i8 %i7, 0
  br i1 %i8, label %bb9, label %bb14

bb9:                                              ; preds = %bb3
  call void @BZ2_bzWriteClose(ptr noundef %i, ptr noundef %arg, i32 noundef 0, ptr noundef null, ptr noundef null)
  %i10 = load i32, ptr %i, align 4
  %i11 = icmp ne i32 %i10, 0
  br i1 %i11, label %bb12, label %bb15

bb12:                                             ; preds = %bb9
  call void @BZ2_bzWriteClose(ptr noundef null, ptr noundef %arg, i32 noundef 1, ptr noundef null, ptr noundef null)
  br label %bb15

bb14:                                             ; preds = %bb3
  call void @BZ2_bzReadClose(ptr noundef %i, ptr noundef %arg)
  br label %bb15

bb15:                                             ; preds = %bb9, %bb12, %bb14
  %i16 = load ptr, ptr @stdin, align 8
  %i17 = icmp ne ptr %i5, %i16
  %i19 = load ptr, ptr @stdout, align 8
  %i20 = icmp ne ptr %i5, %i19
  %or.cond = select i1 %i17, i1 %i20, i1 false
  br i1 %or.cond, label %bb21, label %bb23

bb21:                                             ; preds = %bb15
  %i22 = call i32 @fclose(ptr noundef %i5)
  br label %bb23

bb23:                                             ; preds = %bb, %bb21, %bb15
  ret void
}

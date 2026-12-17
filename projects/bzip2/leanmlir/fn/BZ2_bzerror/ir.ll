; BZ2_bzerror (bzlib.c:1562-1569), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.bzFile = type { ptr, [5000 x i8], i32, i8, %struct.bz_stream, i32, i8 }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }

@bzerrorstrings = internal global [16 x ptr] [ptr @.str.10, ptr @.str.11, ptr @.str.12, ptr @.str.13, ptr @.str.14, ptr @.str.15, ptr @.str.16, ptr @.str.17, ptr @.str.18, ptr @.str.19, ptr @.str.20, ptr @.str.20, ptr @.str.20, ptr @.str.20, ptr @.str.20, ptr @.str.20], align 16

define dso_local ptr @BZ2_bzerror(ptr noundef %arg, ptr noundef %arg1) #0 {
bb:
  %i = getelementptr inbounds %struct.bzFile, ptr %arg, i32 0, i32 5
  %i2 = load i32, ptr %i, align 8
  %i3 = icmp sgt i32 %i2, 0
  %spec.select = select i1 %i3, i32 0, i32 %i2
  store i32 %spec.select, ptr %arg1, align 4
  %i6 = mul nsw i32 %spec.select, -1
  %i7 = sext i32 %i6 to i64
  %i8 = getelementptr inbounds [16 x ptr], ptr @bzerrorstrings, i64 0, i64 %i7
  %i9 = load ptr, ptr %i8, align 8
  ret ptr %i9
}

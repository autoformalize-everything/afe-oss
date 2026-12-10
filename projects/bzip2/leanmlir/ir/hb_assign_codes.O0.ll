define dso_local void @BZ2_hbAssignCodes(ptr noundef %code, ptr noundef %length, i32 noundef %minLen, i32 noundef %maxLen, i32 noundef %alphaSize) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.end, %entry
  %n.0 = phi i32 [ %minLen, %entry ], [ %inc10, %for.end ]
  %vec.0 = phi i32 [ 0, %entry ], [ %shl, %for.end ]
  %cmp = icmp sle i32 %n.0, %maxLen
  br i1 %cmp, label %for.cond1, label %for.end11

for.cond1:                                        ; preds = %for.cond, %for.inc
  %vec.1 = phi i32 [ %vec.2, %for.inc ], [ %vec.0, %for.cond ]
  %i.0 = phi i32 [ %inc8, %for.inc ], [ 0, %for.cond ]
  %cmp2 = icmp slt i32 %i.0, %alphaSize
  br i1 %cmp2, label %for.body3, label %for.end

for.body3:                                        ; preds = %for.cond1
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds i8, ptr %length, i64 %idxprom
  %i = load i8, ptr %arrayidx, align 1
  %conv = zext i8 %i to i32
  %cmp4 = icmp eq i32 %conv, %n.0
  br i1 %cmp4, label %if.then, label %for.inc

if.then:                                          ; preds = %for.body3
  %idxprom6 = sext i32 %i.0 to i64
  %arrayidx7 = getelementptr inbounds i32, ptr %code, i64 %idxprom6
  store i32 %vec.1, ptr %arrayidx7, align 4
  %inc = add nsw i32 %vec.1, 1
  br label %for.inc

for.inc:                                          ; preds = %for.body3, %if.then
  %vec.2 = phi i32 [ %inc, %if.then ], [ %vec.1, %for.body3 ]
  %inc8 = add nsw i32 %i.0, 1
  br label %for.cond1, !llvm.loop !14

for.end:                                          ; preds = %for.cond1
  %shl = shl i32 %vec.1, 1
  %inc10 = add nsw i32 %n.0, 1
  br label %for.cond, !llvm.loop !15

for.end11:                                        ; preds = %for.cond
  ret void
}

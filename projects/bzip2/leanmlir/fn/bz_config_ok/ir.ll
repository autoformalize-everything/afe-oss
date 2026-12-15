; bz_config_ok (bzlib.c:90-97), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg



define internal i32 @bz_config_ok() #0 {
bb:
  ret i32 1
}

; BZ2_decompress (decompress.c:106-647), from clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S and opt-19 -passes=mem2reg,instnamer,simplifycfg

%struct.DState = type { ptr, i32, i8, i32, i8, i32, i32, i32, i32, i32, i8, i32, i32, i32, i32, i32, [256 x i32], i32, [257 x i32], [257 x i32], ptr, ptr, ptr, i32, i32, i32, i32, i32, [256 x i8], [16 x i8], [256 x i8], [4096 x i8], [16 x i32], [18002 x i8], [18002 x i8], [6 x [258 x i8]], [6 x [258 x i32]], [6 x [258 x i32]], [6 x [258 x i32]], [6 x i32], i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, ptr, ptr, ptr }
%struct.bz_stream = type { ptr, i32, i32, i32, ptr, i32, i32, i32, ptr, ptr, ptr, ptr }

@.str = private unnamed_addr constant [20 x i8] c"\0A    [%d: huff+mtf \00", align 1
@.str.1 = private unnamed_addr constant [7 x i8] c"rt+rld\00", align 1
@BZ2_rNums = external global [512 x i32], align 16
@stderr = external global ptr, align 8

define dso_local i32 @BZ2_decompress(ptr noundef %arg) #0 {
bb:
  %i = alloca [6 x i8], align 1
  %i369 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i370 = load ptr, ptr %i369, align 8
  %i371 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  %i372 = load i32, ptr %i371, align 8
  %i373 = icmp eq i32 %i372, 10
  br i1 %i373, label %bb374, label %bb399

bb374:                                            ; preds = %bb
  %i375 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 40
  store i32 0, ptr %i375, align 4
  %i376 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 41
  store i32 0, ptr %i376, align 8
  %i377 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 42
  store i32 0, ptr %i377, align 4
  %i378 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 43
  store i32 0, ptr %i378, align 8
  %i379 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 44
  store i32 0, ptr %i379, align 4
  %i380 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 45
  store i32 0, ptr %i380, align 8
  %i381 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 46
  store i32 0, ptr %i381, align 4
  %i382 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 47
  store i32 0, ptr %i382, align 8
  %i383 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 48
  store i32 0, ptr %i383, align 4
  %i384 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 49
  store i32 0, ptr %i384, align 8
  %i385 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 50
  store i32 0, ptr %i385, align 4
  %i386 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  store i32 0, ptr %i386, align 8
  %i387 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 52
  store i32 0, ptr %i387, align 4
  %i388 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 53
  store i32 0, ptr %i388, align 8
  %i389 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 54
  store i32 0, ptr %i389, align 4
  %i390 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 55
  store i32 0, ptr %i390, align 8
  %i391 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 56
  store i32 0, ptr %i391, align 4
  %i392 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 57
  store i32 0, ptr %i392, align 8
  %i393 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 58
  store i32 0, ptr %i393, align 4
  %i394 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 59
  store i32 0, ptr %i394, align 8
  %i395 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 60
  store i32 0, ptr %i395, align 4
  %i396 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 61
  store ptr null, ptr %i396, align 8
  %i397 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 62
  store ptr null, ptr %i397, align 8
  %i398 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 63
  store ptr null, ptr %i398, align 8
  br label %bb399

bb399:                                            ; preds = %bb374, %bb
  %i400 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 40
  %i401 = load i32, ptr %i400, align 4
  %i402 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 41
  %i403 = load i32, ptr %i402, align 8
  %i404 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 42
  %i405 = load i32, ptr %i404, align 4
  %i406 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 43
  %i407 = load i32, ptr %i406, align 8
  %i408 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 44
  %i409 = load i32, ptr %i408, align 4
  %i410 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 45
  %i411 = load i32, ptr %i410, align 8
  %i412 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 46
  %i413 = load i32, ptr %i412, align 4
  %i414 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 47
  %i415 = load i32, ptr %i414, align 8
  %i416 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 48
  %i417 = load i32, ptr %i416, align 4
  %i418 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 49
  %i419 = load i32, ptr %i418, align 8
  %i420 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 50
  %i421 = load i32, ptr %i420, align 4
  %i422 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  %i423 = load i32, ptr %i422, align 8
  %i424 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 52
  %i425 = load i32, ptr %i424, align 4
  %i426 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 53
  %i427 = load i32, ptr %i426, align 8
  %i428 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 54
  %i429 = load i32, ptr %i428, align 4
  %i430 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 55
  %i431 = load i32, ptr %i430, align 8
  %i432 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 56
  %i433 = load i32, ptr %i432, align 4
  %i434 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 57
  %i435 = load i32, ptr %i434, align 8
  %i436 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 58
  %i437 = load i32, ptr %i436, align 4
  %i438 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 59
  %i439 = load i32, ptr %i438, align 8
  %i440 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 60
  %i441 = load i32, ptr %i440, align 4
  %i442 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 61
  %i443 = load ptr, ptr %i442, align 8
  %i444 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 62
  %i445 = load ptr, ptr %i444, align 8
  %i446 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 63
  %i447 = load ptr, ptr %i446, align 8
  %i448 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  %i449 = load i32, ptr %i448, align 8
  switch i32 %i449, label %bb4778 [
    i32 10, label %bb450
    i32 11, label %bb522
    i32 12, label %bb594
    i32 13, label %bb666
    i32 14, label %bb804
    i32 15, label %bb880
    i32 16, label %bb952
    i32 17, label %bb1024
    i32 18, label %bb1096
    i32 19, label %bb1168
    i32 20, label %bb1253
    i32 21, label %bb1327
    i32 22, label %bb1401
    i32 23, label %bb1475
    i32 24, label %bb1549
    i32 25, label %bb1619
    i32 26, label %bb1693
    i32 27, label %bb1767
    i32 28, label %bb1858
    i32 29, label %bb1961
    i32 30, label %bb2053
    i32 31, label %bb2125
    i32 32, label %bb2199
    i32 33, label %bb2331
    i32 34, label %bb2407
    i32 35, label %bb2479
    i32 36, label %bb2699
    i32 37, label %bb2779
    i32 38, label %bb2922
    i32 39, label %bb3002
    i32 40, label %bb3395
    i32 41, label %bb3475
    i32 42, label %bb4120
    i32 43, label %bb4192
    i32 44, label %bb4264
    i32 45, label %bb4336
    i32 46, label %bb4408
    i32 47, label %bb4481
    i32 48, label %bb4555
    i32 49, label %bb4629
    i32 50, label %bb4703
  ]

bb450:                                            ; preds = %bb399
  %i451 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 10, ptr %i451, align 8
  br label %bb452

bb452:                                            ; preds = %bb516, %bb450
  %i453 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i454 = load i32, ptr %i453, align 4
  %i455 = icmp sge i32 %i454, 8
  br i1 %i455, label %bb456, label %bb468

bb456:                                            ; preds = %bb452
  %i457 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i458 = load i32, ptr %i457, align 8
  %i459 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i460 = load i32, ptr %i459, align 4
  %i461 = sub nsw i32 %i460, 8
  %i462 = lshr i32 %i458, %i461
  %i463 = and i32 %i462, 255
  %i464 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i465 = load i32, ptr %i464, align 4
  %i466 = sub nsw i32 %i465, 8
  store i32 %i466, ptr %i464, align 4
  %i467 = trunc i32 %i463 to i8
  %i518 = zext i8 %i467 to i32
  %i519 = icmp ne i32 %i518, 66
  br i1 %i519, label %bb4780, label %bb522

bb468:                                            ; preds = %bb452
  %i469 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i470 = load ptr, ptr %i469, align 8
  %i471 = getelementptr inbounds %struct.bz_stream, ptr %i470, i32 0, i32 1
  %i472 = load i32, ptr %i471, align 8
  %i473 = icmp eq i32 %i472, 0
  br i1 %i473, label %bb4780, label %bb475

bb475:                                            ; preds = %bb468
  %i476 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i477 = load i32, ptr %i476, align 8
  %i478 = shl i32 %i477, 8
  %i479 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i480 = load ptr, ptr %i479, align 8
  %i481 = getelementptr inbounds %struct.bz_stream, ptr %i480, i32 0, i32 0
  %i482 = load ptr, ptr %i481, align 8
  %i483 = load i8, ptr %i482, align 1
  %i484 = zext i8 %i483 to i32
  %i485 = or i32 %i478, %i484
  %i486 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i485, ptr %i486, align 8
  %i487 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i488 = load i32, ptr %i487, align 4
  %i489 = add nsw i32 %i488, 8
  store i32 %i489, ptr %i487, align 4
  %i490 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i491 = load ptr, ptr %i490, align 8
  %i492 = getelementptr inbounds %struct.bz_stream, ptr %i491, i32 0, i32 0
  %i493 = load ptr, ptr %i492, align 8
  %i494 = getelementptr inbounds i8, ptr %i493, i32 1
  store ptr %i494, ptr %i492, align 8
  %i495 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i496 = load ptr, ptr %i495, align 8
  %i497 = getelementptr inbounds %struct.bz_stream, ptr %i496, i32 0, i32 1
  %i498 = load i32, ptr %i497, align 8
  %i499 = add i32 %i498, -1
  store i32 %i499, ptr %i497, align 8
  %i500 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i501 = load ptr, ptr %i500, align 8
  %i502 = getelementptr inbounds %struct.bz_stream, ptr %i501, i32 0, i32 2
  %i503 = load i32, ptr %i502, align 4
  %i504 = add i32 %i503, 1
  store i32 %i504, ptr %i502, align 4
  %i505 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i506 = load ptr, ptr %i505, align 8
  %i507 = getelementptr inbounds %struct.bz_stream, ptr %i506, i32 0, i32 2
  %i508 = load i32, ptr %i507, align 4
  %i509 = icmp eq i32 %i508, 0
  br i1 %i509, label %bb510, label %bb516

bb510:                                            ; preds = %bb475
  %i511 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i512 = load ptr, ptr %i511, align 8
  %i513 = getelementptr inbounds %struct.bz_stream, ptr %i512, i32 0, i32 3
  %i514 = load i32, ptr %i513, align 8
  %i515 = add i32 %i514, 1
  store i32 %i515, ptr %i513, align 8
  br label %bb516

bb516:                                            ; preds = %bb510, %bb475
  br label %bb452

bb522:                                            ; preds = %bb456, %bb399
  %i523 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 11, ptr %i523, align 8
  br label %bb524

bb524:                                            ; preds = %bb588, %bb522
  %i525 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i526 = load i32, ptr %i525, align 4
  %i527 = icmp sge i32 %i526, 8
  br i1 %i527, label %bb528, label %bb540

bb528:                                            ; preds = %bb524
  %i529 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i530 = load i32, ptr %i529, align 8
  %i531 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i532 = load i32, ptr %i531, align 4
  %i533 = sub nsw i32 %i532, 8
  %i534 = lshr i32 %i530, %i533
  %i535 = and i32 %i534, 255
  %i536 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i537 = load i32, ptr %i536, align 4
  %i538 = sub nsw i32 %i537, 8
  store i32 %i538, ptr %i536, align 4
  %i539 = trunc i32 %i535 to i8
  %i590 = zext i8 %i539 to i32
  %i591 = icmp ne i32 %i590, 90
  br i1 %i591, label %bb4780, label %bb594

bb540:                                            ; preds = %bb524
  %i541 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i542 = load ptr, ptr %i541, align 8
  %i543 = getelementptr inbounds %struct.bz_stream, ptr %i542, i32 0, i32 1
  %i544 = load i32, ptr %i543, align 8
  %i545 = icmp eq i32 %i544, 0
  br i1 %i545, label %bb4780, label %bb547

bb547:                                            ; preds = %bb540
  %i548 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i549 = load i32, ptr %i548, align 8
  %i550 = shl i32 %i549, 8
  %i551 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i552 = load ptr, ptr %i551, align 8
  %i553 = getelementptr inbounds %struct.bz_stream, ptr %i552, i32 0, i32 0
  %i554 = load ptr, ptr %i553, align 8
  %i555 = load i8, ptr %i554, align 1
  %i556 = zext i8 %i555 to i32
  %i557 = or i32 %i550, %i556
  %i558 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i557, ptr %i558, align 8
  %i559 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i560 = load i32, ptr %i559, align 4
  %i561 = add nsw i32 %i560, 8
  store i32 %i561, ptr %i559, align 4
  %i562 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i563 = load ptr, ptr %i562, align 8
  %i564 = getelementptr inbounds %struct.bz_stream, ptr %i563, i32 0, i32 0
  %i565 = load ptr, ptr %i564, align 8
  %i566 = getelementptr inbounds i8, ptr %i565, i32 1
  store ptr %i566, ptr %i564, align 8
  %i567 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i568 = load ptr, ptr %i567, align 8
  %i569 = getelementptr inbounds %struct.bz_stream, ptr %i568, i32 0, i32 1
  %i570 = load i32, ptr %i569, align 8
  %i571 = add i32 %i570, -1
  store i32 %i571, ptr %i569, align 8
  %i572 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i573 = load ptr, ptr %i572, align 8
  %i574 = getelementptr inbounds %struct.bz_stream, ptr %i573, i32 0, i32 2
  %i575 = load i32, ptr %i574, align 4
  %i576 = add i32 %i575, 1
  store i32 %i576, ptr %i574, align 4
  %i577 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i578 = load ptr, ptr %i577, align 8
  %i579 = getelementptr inbounds %struct.bz_stream, ptr %i578, i32 0, i32 2
  %i580 = load i32, ptr %i579, align 4
  %i581 = icmp eq i32 %i580, 0
  br i1 %i581, label %bb582, label %bb588

bb582:                                            ; preds = %bb547
  %i583 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i584 = load ptr, ptr %i583, align 8
  %i585 = getelementptr inbounds %struct.bz_stream, ptr %i584, i32 0, i32 3
  %i586 = load i32, ptr %i585, align 8
  %i587 = add i32 %i586, 1
  store i32 %i587, ptr %i585, align 8
  br label %bb588

bb588:                                            ; preds = %bb582, %bb547
  br label %bb524

bb594:                                            ; preds = %bb528, %bb399
  %i595 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 12, ptr %i595, align 8
  br label %bb596

bb596:                                            ; preds = %bb660, %bb594
  %i597 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i598 = load i32, ptr %i597, align 4
  %i599 = icmp sge i32 %i598, 8
  br i1 %i599, label %bb600, label %bb612

bb600:                                            ; preds = %bb596
  %i601 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i602 = load i32, ptr %i601, align 8
  %i603 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i604 = load i32, ptr %i603, align 4
  %i605 = sub nsw i32 %i604, 8
  %i606 = lshr i32 %i602, %i605
  %i607 = and i32 %i606, 255
  %i608 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i609 = load i32, ptr %i608, align 4
  %i610 = sub nsw i32 %i609, 8
  store i32 %i610, ptr %i608, align 4
  %i611 = trunc i32 %i607 to i8
  %i662 = zext i8 %i611 to i32
  %i663 = icmp ne i32 %i662, 104
  br i1 %i663, label %bb4780, label %bb666

bb612:                                            ; preds = %bb596
  %i613 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i614 = load ptr, ptr %i613, align 8
  %i615 = getelementptr inbounds %struct.bz_stream, ptr %i614, i32 0, i32 1
  %i616 = load i32, ptr %i615, align 8
  %i617 = icmp eq i32 %i616, 0
  br i1 %i617, label %bb4780, label %bb619

bb619:                                            ; preds = %bb612
  %i620 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i621 = load i32, ptr %i620, align 8
  %i622 = shl i32 %i621, 8
  %i623 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i624 = load ptr, ptr %i623, align 8
  %i625 = getelementptr inbounds %struct.bz_stream, ptr %i624, i32 0, i32 0
  %i626 = load ptr, ptr %i625, align 8
  %i627 = load i8, ptr %i626, align 1
  %i628 = zext i8 %i627 to i32
  %i629 = or i32 %i622, %i628
  %i630 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i629, ptr %i630, align 8
  %i631 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i632 = load i32, ptr %i631, align 4
  %i633 = add nsw i32 %i632, 8
  store i32 %i633, ptr %i631, align 4
  %i634 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i635 = load ptr, ptr %i634, align 8
  %i636 = getelementptr inbounds %struct.bz_stream, ptr %i635, i32 0, i32 0
  %i637 = load ptr, ptr %i636, align 8
  %i638 = getelementptr inbounds i8, ptr %i637, i32 1
  store ptr %i638, ptr %i636, align 8
  %i639 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i640 = load ptr, ptr %i639, align 8
  %i641 = getelementptr inbounds %struct.bz_stream, ptr %i640, i32 0, i32 1
  %i642 = load i32, ptr %i641, align 8
  %i643 = add i32 %i642, -1
  store i32 %i643, ptr %i641, align 8
  %i644 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i645 = load ptr, ptr %i644, align 8
  %i646 = getelementptr inbounds %struct.bz_stream, ptr %i645, i32 0, i32 2
  %i647 = load i32, ptr %i646, align 4
  %i648 = add i32 %i647, 1
  store i32 %i648, ptr %i646, align 4
  %i649 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i650 = load ptr, ptr %i649, align 8
  %i651 = getelementptr inbounds %struct.bz_stream, ptr %i650, i32 0, i32 2
  %i652 = load i32, ptr %i651, align 4
  %i653 = icmp eq i32 %i652, 0
  br i1 %i653, label %bb654, label %bb660

bb654:                                            ; preds = %bb619
  %i655 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i656 = load ptr, ptr %i655, align 8
  %i657 = getelementptr inbounds %struct.bz_stream, ptr %i656, i32 0, i32 3
  %i658 = load i32, ptr %i657, align 8
  %i659 = add i32 %i658, 1
  store i32 %i659, ptr %i657, align 8
  br label %bb660

bb660:                                            ; preds = %bb654, %bb619
  br label %bb596

bb666:                                            ; preds = %bb600, %bb399
  %i667 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 13, ptr %i667, align 8
  br label %bb668

bb668:                                            ; preds = %bb732, %bb666
  %i669 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i670 = load i32, ptr %i669, align 4
  %i671 = icmp sge i32 %i670, 8
  br i1 %i671, label %bb672, label %bb684

bb672:                                            ; preds = %bb668
  %i673 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i674 = load i32, ptr %i673, align 8
  %i675 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i676 = load i32, ptr %i675, align 4
  %i677 = sub nsw i32 %i676, 8
  %i678 = lshr i32 %i674, %i677
  %i679 = and i32 %i678, 255
  %i680 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i681 = load i32, ptr %i680, align 4
  %i682 = sub nsw i32 %i681, 8
  store i32 %i682, ptr %i680, align 4
  %i683 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  store i32 %i679, ptr %i683, align 8
  %i734 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i735 = load i32, ptr %i734, align 8
  %i736 = icmp slt i32 %i735, 49
  br i1 %i736, label %bb4780, label %bb737

bb684:                                            ; preds = %bb668
  %i685 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i686 = load ptr, ptr %i685, align 8
  %i687 = getelementptr inbounds %struct.bz_stream, ptr %i686, i32 0, i32 1
  %i688 = load i32, ptr %i687, align 8
  %i689 = icmp eq i32 %i688, 0
  br i1 %i689, label %bb4780, label %bb691

bb691:                                            ; preds = %bb684
  %i692 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i693 = load i32, ptr %i692, align 8
  %i694 = shl i32 %i693, 8
  %i695 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i696 = load ptr, ptr %i695, align 8
  %i697 = getelementptr inbounds %struct.bz_stream, ptr %i696, i32 0, i32 0
  %i698 = load ptr, ptr %i697, align 8
  %i699 = load i8, ptr %i698, align 1
  %i700 = zext i8 %i699 to i32
  %i701 = or i32 %i694, %i700
  %i702 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i701, ptr %i702, align 8
  %i703 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i704 = load i32, ptr %i703, align 4
  %i705 = add nsw i32 %i704, 8
  store i32 %i705, ptr %i703, align 4
  %i706 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i707 = load ptr, ptr %i706, align 8
  %i708 = getelementptr inbounds %struct.bz_stream, ptr %i707, i32 0, i32 0
  %i709 = load ptr, ptr %i708, align 8
  %i710 = getelementptr inbounds i8, ptr %i709, i32 1
  store ptr %i710, ptr %i708, align 8
  %i711 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i712 = load ptr, ptr %i711, align 8
  %i713 = getelementptr inbounds %struct.bz_stream, ptr %i712, i32 0, i32 1
  %i714 = load i32, ptr %i713, align 8
  %i715 = add i32 %i714, -1
  store i32 %i715, ptr %i713, align 8
  %i716 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i717 = load ptr, ptr %i716, align 8
  %i718 = getelementptr inbounds %struct.bz_stream, ptr %i717, i32 0, i32 2
  %i719 = load i32, ptr %i718, align 4
  %i720 = add i32 %i719, 1
  store i32 %i720, ptr %i718, align 4
  %i721 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i722 = load ptr, ptr %i721, align 8
  %i723 = getelementptr inbounds %struct.bz_stream, ptr %i722, i32 0, i32 2
  %i724 = load i32, ptr %i723, align 4
  %i725 = icmp eq i32 %i724, 0
  br i1 %i725, label %bb726, label %bb732

bb726:                                            ; preds = %bb691
  %i727 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i728 = load ptr, ptr %i727, align 8
  %i729 = getelementptr inbounds %struct.bz_stream, ptr %i728, i32 0, i32 3
  %i730 = load i32, ptr %i729, align 8
  %i731 = add i32 %i730, 1
  store i32 %i731, ptr %i729, align 8
  br label %bb732

bb732:                                            ; preds = %bb726, %bb691
  br label %bb668

bb737:                                            ; preds = %bb672
  %i738 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i739 = load i32, ptr %i738, align 8
  %i740 = icmp sgt i32 %i739, 57
  br i1 %i740, label %bb4780, label %bb742

bb742:                                            ; preds = %bb737
  %i743 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i744 = load i32, ptr %i743, align 8
  %i745 = sub nsw i32 %i744, 48
  store i32 %i745, ptr %i743, align 8
  %i746 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 10
  %i747 = load i8, ptr %i746, align 4
  %i748 = icmp ne i8 %i747, 0
  br i1 %i748, label %bb749, label %bb785

bb749:                                            ; preds = %bb742
  %i750 = getelementptr inbounds %struct.bz_stream, ptr %i370, i32 0, i32 9
  %i751 = load ptr, ptr %i750, align 8
  %i752 = getelementptr inbounds %struct.bz_stream, ptr %i370, i32 0, i32 11
  %i753 = load ptr, ptr %i752, align 8
  %i754 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i755 = load i32, ptr %i754, align 8
  %i756 = mul nsw i32 %i755, 100000
  %i757 = sext i32 %i756 to i64
  %i758 = mul i64 %i757, 2
  %i759 = trunc i64 %i758 to i32
  %i760 = call ptr %i751(ptr noundef %i753, i32 noundef %i759, i32 noundef 1)
  %i761 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  store ptr %i760, ptr %i761, align 8
  %i762 = getelementptr inbounds %struct.bz_stream, ptr %i370, i32 0, i32 9
  %i763 = load ptr, ptr %i762, align 8
  %i764 = getelementptr inbounds %struct.bz_stream, ptr %i370, i32 0, i32 11
  %i765 = load ptr, ptr %i764, align 8
  %i766 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i767 = load i32, ptr %i766, align 8
  %i768 = mul nsw i32 %i767, 100000
  %i769 = add nsw i32 1, %i768
  %i770 = ashr i32 %i769, 1
  %i771 = sext i32 %i770 to i64
  %i772 = mul i64 %i771, 1
  %i773 = trunc i64 %i772 to i32
  %i774 = call ptr %i763(ptr noundef %i765, i32 noundef %i773, i32 noundef 1)
  %i775 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  store ptr %i774, ptr %i775, align 8
  %i776 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i777 = load ptr, ptr %i776, align 8
  %i778 = icmp eq ptr %i777, null
  br i1 %i778, label %bb4780, label %bb779

bb779:                                            ; preds = %bb749
  %i780 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i781 = load ptr, ptr %i780, align 8
  %i782 = icmp eq ptr %i781, null
  br i1 %i782, label %bb4780, label %bb804

bb785:                                            ; preds = %bb742
  %i786 = getelementptr inbounds %struct.bz_stream, ptr %i370, i32 0, i32 9
  %i787 = load ptr, ptr %i786, align 8
  %i788 = getelementptr inbounds %struct.bz_stream, ptr %i370, i32 0, i32 11
  %i789 = load ptr, ptr %i788, align 8
  %i790 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i791 = load i32, ptr %i790, align 8
  %i792 = mul nsw i32 %i791, 100000
  %i793 = sext i32 %i792 to i64
  %i794 = mul i64 %i793, 4
  %i795 = trunc i64 %i794 to i32
  %i796 = call ptr %i787(ptr noundef %i789, i32 noundef %i795, i32 noundef 1)
  %i797 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 20
  store ptr %i796, ptr %i797, align 8
  %i798 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 20
  %i799 = load ptr, ptr %i798, align 8
  %i800 = icmp eq ptr %i799, null
  br i1 %i800, label %bb4780, label %bb804

bb804:                                            ; preds = %bb779, %bb785, %bb399
  %i805 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 14, ptr %i805, align 8
  br label %bb806

bb806:                                            ; preds = %bb870, %bb804
  %i807 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i808 = load i32, ptr %i807, align 4
  %i809 = icmp sge i32 %i808, 8
  br i1 %i809, label %bb810, label %bb822

bb810:                                            ; preds = %bb806
  %i811 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i812 = load i32, ptr %i811, align 8
  %i813 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i814 = load i32, ptr %i813, align 4
  %i815 = sub nsw i32 %i814, 8
  %i816 = lshr i32 %i812, %i815
  %i817 = and i32 %i816, 255
  %i818 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i819 = load i32, ptr %i818, align 4
  %i820 = sub nsw i32 %i819, 8
  store i32 %i820, ptr %i818, align 4
  %i821 = trunc i32 %i817 to i8
  %i872 = zext i8 %i821 to i32
  %i873 = icmp eq i32 %i872, 23
  br i1 %i873, label %bb4120, label %bb875

bb822:                                            ; preds = %bb806
  %i823 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i824 = load ptr, ptr %i823, align 8
  %i825 = getelementptr inbounds %struct.bz_stream, ptr %i824, i32 0, i32 1
  %i826 = load i32, ptr %i825, align 8
  %i827 = icmp eq i32 %i826, 0
  br i1 %i827, label %bb4780, label %bb829

bb829:                                            ; preds = %bb822
  %i830 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i831 = load i32, ptr %i830, align 8
  %i832 = shl i32 %i831, 8
  %i833 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i834 = load ptr, ptr %i833, align 8
  %i835 = getelementptr inbounds %struct.bz_stream, ptr %i834, i32 0, i32 0
  %i836 = load ptr, ptr %i835, align 8
  %i837 = load i8, ptr %i836, align 1
  %i838 = zext i8 %i837 to i32
  %i839 = or i32 %i832, %i838
  %i840 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i839, ptr %i840, align 8
  %i841 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i842 = load i32, ptr %i841, align 4
  %i843 = add nsw i32 %i842, 8
  store i32 %i843, ptr %i841, align 4
  %i844 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i845 = load ptr, ptr %i844, align 8
  %i846 = getelementptr inbounds %struct.bz_stream, ptr %i845, i32 0, i32 0
  %i847 = load ptr, ptr %i846, align 8
  %i848 = getelementptr inbounds i8, ptr %i847, i32 1
  store ptr %i848, ptr %i846, align 8
  %i849 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i850 = load ptr, ptr %i849, align 8
  %i851 = getelementptr inbounds %struct.bz_stream, ptr %i850, i32 0, i32 1
  %i852 = load i32, ptr %i851, align 8
  %i853 = add i32 %i852, -1
  store i32 %i853, ptr %i851, align 8
  %i854 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i855 = load ptr, ptr %i854, align 8
  %i856 = getelementptr inbounds %struct.bz_stream, ptr %i855, i32 0, i32 2
  %i857 = load i32, ptr %i856, align 4
  %i858 = add i32 %i857, 1
  store i32 %i858, ptr %i856, align 4
  %i859 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i860 = load ptr, ptr %i859, align 8
  %i861 = getelementptr inbounds %struct.bz_stream, ptr %i860, i32 0, i32 2
  %i862 = load i32, ptr %i861, align 4
  %i863 = icmp eq i32 %i862, 0
  br i1 %i863, label %bb864, label %bb870

bb864:                                            ; preds = %bb829
  %i865 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i866 = load ptr, ptr %i865, align 8
  %i867 = getelementptr inbounds %struct.bz_stream, ptr %i866, i32 0, i32 3
  %i868 = load i32, ptr %i867, align 8
  %i869 = add i32 %i868, 1
  store i32 %i869, ptr %i867, align 8
  br label %bb870

bb870:                                            ; preds = %bb864, %bb829
  br label %bb806

bb875:                                            ; preds = %bb810
  %i876 = zext i8 %i821 to i32
  %i877 = icmp ne i32 %i876, 49
  br i1 %i877, label %bb4780, label %bb880

bb880:                                            ; preds = %bb875, %bb399
  %i881 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 15, ptr %i881, align 8
  br label %bb882

bb882:                                            ; preds = %bb946, %bb880
  %i883 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i884 = load i32, ptr %i883, align 4
  %i885 = icmp sge i32 %i884, 8
  br i1 %i885, label %bb886, label %bb898

bb886:                                            ; preds = %bb882
  %i887 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i888 = load i32, ptr %i887, align 8
  %i889 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i890 = load i32, ptr %i889, align 4
  %i891 = sub nsw i32 %i890, 8
  %i892 = lshr i32 %i888, %i891
  %i893 = and i32 %i892, 255
  %i894 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i895 = load i32, ptr %i894, align 4
  %i896 = sub nsw i32 %i895, 8
  store i32 %i896, ptr %i894, align 4
  %i897 = trunc i32 %i893 to i8
  %i948 = zext i8 %i897 to i32
  %i949 = icmp ne i32 %i948, 65
  br i1 %i949, label %bb4780, label %bb952

bb898:                                            ; preds = %bb882
  %i899 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i900 = load ptr, ptr %i899, align 8
  %i901 = getelementptr inbounds %struct.bz_stream, ptr %i900, i32 0, i32 1
  %i902 = load i32, ptr %i901, align 8
  %i903 = icmp eq i32 %i902, 0
  br i1 %i903, label %bb4780, label %bb905

bb905:                                            ; preds = %bb898
  %i906 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i907 = load i32, ptr %i906, align 8
  %i908 = shl i32 %i907, 8
  %i909 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i910 = load ptr, ptr %i909, align 8
  %i911 = getelementptr inbounds %struct.bz_stream, ptr %i910, i32 0, i32 0
  %i912 = load ptr, ptr %i911, align 8
  %i913 = load i8, ptr %i912, align 1
  %i914 = zext i8 %i913 to i32
  %i915 = or i32 %i908, %i914
  %i916 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i915, ptr %i916, align 8
  %i917 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i918 = load i32, ptr %i917, align 4
  %i919 = add nsw i32 %i918, 8
  store i32 %i919, ptr %i917, align 4
  %i920 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i921 = load ptr, ptr %i920, align 8
  %i922 = getelementptr inbounds %struct.bz_stream, ptr %i921, i32 0, i32 0
  %i923 = load ptr, ptr %i922, align 8
  %i924 = getelementptr inbounds i8, ptr %i923, i32 1
  store ptr %i924, ptr %i922, align 8
  %i925 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i926 = load ptr, ptr %i925, align 8
  %i927 = getelementptr inbounds %struct.bz_stream, ptr %i926, i32 0, i32 1
  %i928 = load i32, ptr %i927, align 8
  %i929 = add i32 %i928, -1
  store i32 %i929, ptr %i927, align 8
  %i930 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i931 = load ptr, ptr %i930, align 8
  %i932 = getelementptr inbounds %struct.bz_stream, ptr %i931, i32 0, i32 2
  %i933 = load i32, ptr %i932, align 4
  %i934 = add i32 %i933, 1
  store i32 %i934, ptr %i932, align 4
  %i935 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i936 = load ptr, ptr %i935, align 8
  %i937 = getelementptr inbounds %struct.bz_stream, ptr %i936, i32 0, i32 2
  %i938 = load i32, ptr %i937, align 4
  %i939 = icmp eq i32 %i938, 0
  br i1 %i939, label %bb940, label %bb946

bb940:                                            ; preds = %bb905
  %i941 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i942 = load ptr, ptr %i941, align 8
  %i943 = getelementptr inbounds %struct.bz_stream, ptr %i942, i32 0, i32 3
  %i944 = load i32, ptr %i943, align 8
  %i945 = add i32 %i944, 1
  store i32 %i945, ptr %i943, align 8
  br label %bb946

bb946:                                            ; preds = %bb940, %bb905
  br label %bb882

bb952:                                            ; preds = %bb886, %bb399
  %i953 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 16, ptr %i953, align 8
  br label %bb954

bb954:                                            ; preds = %bb1018, %bb952
  %i955 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i956 = load i32, ptr %i955, align 4
  %i957 = icmp sge i32 %i956, 8
  br i1 %i957, label %bb958, label %bb970

bb958:                                            ; preds = %bb954
  %i959 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i960 = load i32, ptr %i959, align 8
  %i961 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i962 = load i32, ptr %i961, align 4
  %i963 = sub nsw i32 %i962, 8
  %i964 = lshr i32 %i960, %i963
  %i965 = and i32 %i964, 255
  %i966 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i967 = load i32, ptr %i966, align 4
  %i968 = sub nsw i32 %i967, 8
  store i32 %i968, ptr %i966, align 4
  %i969 = trunc i32 %i965 to i8
  %i1020 = zext i8 %i969 to i32
  %i1021 = icmp ne i32 %i1020, 89
  br i1 %i1021, label %bb4780, label %bb1024

bb970:                                            ; preds = %bb954
  %i971 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i972 = load ptr, ptr %i971, align 8
  %i973 = getelementptr inbounds %struct.bz_stream, ptr %i972, i32 0, i32 1
  %i974 = load i32, ptr %i973, align 8
  %i975 = icmp eq i32 %i974, 0
  br i1 %i975, label %bb4780, label %bb977

bb977:                                            ; preds = %bb970
  %i978 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i979 = load i32, ptr %i978, align 8
  %i980 = shl i32 %i979, 8
  %i981 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i982 = load ptr, ptr %i981, align 8
  %i983 = getelementptr inbounds %struct.bz_stream, ptr %i982, i32 0, i32 0
  %i984 = load ptr, ptr %i983, align 8
  %i985 = load i8, ptr %i984, align 1
  %i986 = zext i8 %i985 to i32
  %i987 = or i32 %i980, %i986
  %i988 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i987, ptr %i988, align 8
  %i989 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i990 = load i32, ptr %i989, align 4
  %i991 = add nsw i32 %i990, 8
  store i32 %i991, ptr %i989, align 4
  %i992 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i993 = load ptr, ptr %i992, align 8
  %i994 = getelementptr inbounds %struct.bz_stream, ptr %i993, i32 0, i32 0
  %i995 = load ptr, ptr %i994, align 8
  %i996 = getelementptr inbounds i8, ptr %i995, i32 1
  store ptr %i996, ptr %i994, align 8
  %i997 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i998 = load ptr, ptr %i997, align 8
  %i999 = getelementptr inbounds %struct.bz_stream, ptr %i998, i32 0, i32 1
  %i1000 = load i32, ptr %i999, align 8
  %i1001 = add i32 %i1000, -1
  store i32 %i1001, ptr %i999, align 8
  %i1002 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1003 = load ptr, ptr %i1002, align 8
  %i1004 = getelementptr inbounds %struct.bz_stream, ptr %i1003, i32 0, i32 2
  %i1005 = load i32, ptr %i1004, align 4
  %i1006 = add i32 %i1005, 1
  store i32 %i1006, ptr %i1004, align 4
  %i1007 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1008 = load ptr, ptr %i1007, align 8
  %i1009 = getelementptr inbounds %struct.bz_stream, ptr %i1008, i32 0, i32 2
  %i1010 = load i32, ptr %i1009, align 4
  %i1011 = icmp eq i32 %i1010, 0
  br i1 %i1011, label %bb1012, label %bb1018

bb1012:                                           ; preds = %bb977
  %i1013 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1014 = load ptr, ptr %i1013, align 8
  %i1015 = getelementptr inbounds %struct.bz_stream, ptr %i1014, i32 0, i32 3
  %i1016 = load i32, ptr %i1015, align 8
  %i1017 = add i32 %i1016, 1
  store i32 %i1017, ptr %i1015, align 8
  br label %bb1018

bb1018:                                           ; preds = %bb1012, %bb977
  br label %bb954

bb1024:                                           ; preds = %bb958, %bb399
  %i1025 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 17, ptr %i1025, align 8
  br label %bb1026

bb1026:                                           ; preds = %bb1090, %bb1024
  %i1027 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1028 = load i32, ptr %i1027, align 4
  %i1029 = icmp sge i32 %i1028, 8
  br i1 %i1029, label %bb1030, label %bb1042

bb1030:                                           ; preds = %bb1026
  %i1031 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1032 = load i32, ptr %i1031, align 8
  %i1033 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1034 = load i32, ptr %i1033, align 4
  %i1035 = sub nsw i32 %i1034, 8
  %i1036 = lshr i32 %i1032, %i1035
  %i1037 = and i32 %i1036, 255
  %i1038 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1039 = load i32, ptr %i1038, align 4
  %i1040 = sub nsw i32 %i1039, 8
  store i32 %i1040, ptr %i1038, align 4
  %i1041 = trunc i32 %i1037 to i8
  %i1092 = zext i8 %i1041 to i32
  %i1093 = icmp ne i32 %i1092, 38
  br i1 %i1093, label %bb4780, label %bb1096

bb1042:                                           ; preds = %bb1026
  %i1043 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1044 = load ptr, ptr %i1043, align 8
  %i1045 = getelementptr inbounds %struct.bz_stream, ptr %i1044, i32 0, i32 1
  %i1046 = load i32, ptr %i1045, align 8
  %i1047 = icmp eq i32 %i1046, 0
  br i1 %i1047, label %bb4780, label %bb1049

bb1049:                                           ; preds = %bb1042
  %i1050 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1051 = load i32, ptr %i1050, align 8
  %i1052 = shl i32 %i1051, 8
  %i1053 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1054 = load ptr, ptr %i1053, align 8
  %i1055 = getelementptr inbounds %struct.bz_stream, ptr %i1054, i32 0, i32 0
  %i1056 = load ptr, ptr %i1055, align 8
  %i1057 = load i8, ptr %i1056, align 1
  %i1058 = zext i8 %i1057 to i32
  %i1059 = or i32 %i1052, %i1058
  %i1060 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i1059, ptr %i1060, align 8
  %i1061 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1062 = load i32, ptr %i1061, align 4
  %i1063 = add nsw i32 %i1062, 8
  store i32 %i1063, ptr %i1061, align 4
  %i1064 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1065 = load ptr, ptr %i1064, align 8
  %i1066 = getelementptr inbounds %struct.bz_stream, ptr %i1065, i32 0, i32 0
  %i1067 = load ptr, ptr %i1066, align 8
  %i1068 = getelementptr inbounds i8, ptr %i1067, i32 1
  store ptr %i1068, ptr %i1066, align 8
  %i1069 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1070 = load ptr, ptr %i1069, align 8
  %i1071 = getelementptr inbounds %struct.bz_stream, ptr %i1070, i32 0, i32 1
  %i1072 = load i32, ptr %i1071, align 8
  %i1073 = add i32 %i1072, -1
  store i32 %i1073, ptr %i1071, align 8
  %i1074 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1075 = load ptr, ptr %i1074, align 8
  %i1076 = getelementptr inbounds %struct.bz_stream, ptr %i1075, i32 0, i32 2
  %i1077 = load i32, ptr %i1076, align 4
  %i1078 = add i32 %i1077, 1
  store i32 %i1078, ptr %i1076, align 4
  %i1079 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1080 = load ptr, ptr %i1079, align 8
  %i1081 = getelementptr inbounds %struct.bz_stream, ptr %i1080, i32 0, i32 2
  %i1082 = load i32, ptr %i1081, align 4
  %i1083 = icmp eq i32 %i1082, 0
  br i1 %i1083, label %bb1084, label %bb1090

bb1084:                                           ; preds = %bb1049
  %i1085 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1086 = load ptr, ptr %i1085, align 8
  %i1087 = getelementptr inbounds %struct.bz_stream, ptr %i1086, i32 0, i32 3
  %i1088 = load i32, ptr %i1087, align 8
  %i1089 = add i32 %i1088, 1
  store i32 %i1089, ptr %i1087, align 8
  br label %bb1090

bb1090:                                           ; preds = %bb1084, %bb1049
  br label %bb1026

bb1096:                                           ; preds = %bb1030, %bb399
  %i1097 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 18, ptr %i1097, align 8
  br label %bb1098

bb1098:                                           ; preds = %bb1162, %bb1096
  %i1099 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1100 = load i32, ptr %i1099, align 4
  %i1101 = icmp sge i32 %i1100, 8
  br i1 %i1101, label %bb1102, label %bb1114

bb1102:                                           ; preds = %bb1098
  %i1103 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1104 = load i32, ptr %i1103, align 8
  %i1105 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1106 = load i32, ptr %i1105, align 4
  %i1107 = sub nsw i32 %i1106, 8
  %i1108 = lshr i32 %i1104, %i1107
  %i1109 = and i32 %i1108, 255
  %i1110 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1111 = load i32, ptr %i1110, align 4
  %i1112 = sub nsw i32 %i1111, 8
  store i32 %i1112, ptr %i1110, align 4
  %i1113 = trunc i32 %i1109 to i8
  %i1164 = zext i8 %i1113 to i32
  %i1165 = icmp ne i32 %i1164, 83
  br i1 %i1165, label %bb4780, label %bb1168

bb1114:                                           ; preds = %bb1098
  %i1115 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1116 = load ptr, ptr %i1115, align 8
  %i1117 = getelementptr inbounds %struct.bz_stream, ptr %i1116, i32 0, i32 1
  %i1118 = load i32, ptr %i1117, align 8
  %i1119 = icmp eq i32 %i1118, 0
  br i1 %i1119, label %bb4780, label %bb1121

bb1121:                                           ; preds = %bb1114
  %i1122 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1123 = load i32, ptr %i1122, align 8
  %i1124 = shl i32 %i1123, 8
  %i1125 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1126 = load ptr, ptr %i1125, align 8
  %i1127 = getelementptr inbounds %struct.bz_stream, ptr %i1126, i32 0, i32 0
  %i1128 = load ptr, ptr %i1127, align 8
  %i1129 = load i8, ptr %i1128, align 1
  %i1130 = zext i8 %i1129 to i32
  %i1131 = or i32 %i1124, %i1130
  %i1132 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i1131, ptr %i1132, align 8
  %i1133 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1134 = load i32, ptr %i1133, align 4
  %i1135 = add nsw i32 %i1134, 8
  store i32 %i1135, ptr %i1133, align 4
  %i1136 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1137 = load ptr, ptr %i1136, align 8
  %i1138 = getelementptr inbounds %struct.bz_stream, ptr %i1137, i32 0, i32 0
  %i1139 = load ptr, ptr %i1138, align 8
  %i1140 = getelementptr inbounds i8, ptr %i1139, i32 1
  store ptr %i1140, ptr %i1138, align 8
  %i1141 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1142 = load ptr, ptr %i1141, align 8
  %i1143 = getelementptr inbounds %struct.bz_stream, ptr %i1142, i32 0, i32 1
  %i1144 = load i32, ptr %i1143, align 8
  %i1145 = add i32 %i1144, -1
  store i32 %i1145, ptr %i1143, align 8
  %i1146 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1147 = load ptr, ptr %i1146, align 8
  %i1148 = getelementptr inbounds %struct.bz_stream, ptr %i1147, i32 0, i32 2
  %i1149 = load i32, ptr %i1148, align 4
  %i1150 = add i32 %i1149, 1
  store i32 %i1150, ptr %i1148, align 4
  %i1151 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1152 = load ptr, ptr %i1151, align 8
  %i1153 = getelementptr inbounds %struct.bz_stream, ptr %i1152, i32 0, i32 2
  %i1154 = load i32, ptr %i1153, align 4
  %i1155 = icmp eq i32 %i1154, 0
  br i1 %i1155, label %bb1156, label %bb1162

bb1156:                                           ; preds = %bb1121
  %i1157 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1158 = load ptr, ptr %i1157, align 8
  %i1159 = getelementptr inbounds %struct.bz_stream, ptr %i1158, i32 0, i32 3
  %i1160 = load i32, ptr %i1159, align 8
  %i1161 = add i32 %i1160, 1
  store i32 %i1161, ptr %i1159, align 8
  br label %bb1162

bb1162:                                           ; preds = %bb1156, %bb1121
  br label %bb1098

bb1168:                                           ; preds = %bb1102, %bb399
  %i1169 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 19, ptr %i1169, align 8
  br label %bb1170

bb1170:                                           ; preds = %bb1234, %bb1168
  %i1171 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1172 = load i32, ptr %i1171, align 4
  %i1173 = icmp sge i32 %i1172, 8
  br i1 %i1173, label %bb1174, label %bb1186

bb1174:                                           ; preds = %bb1170
  %i1175 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1176 = load i32, ptr %i1175, align 8
  %i1177 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1178 = load i32, ptr %i1177, align 4
  %i1179 = sub nsw i32 %i1178, 8
  %i1180 = lshr i32 %i1176, %i1179
  %i1181 = and i32 %i1180, 255
  %i1182 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1183 = load i32, ptr %i1182, align 4
  %i1184 = sub nsw i32 %i1183, 8
  store i32 %i1184, ptr %i1182, align 4
  %i1185 = trunc i32 %i1181 to i8
  %i1236 = zext i8 %i1185 to i32
  %i1237 = icmp ne i32 %i1236, 89
  br i1 %i1237, label %bb4780, label %bb1239

bb1186:                                           ; preds = %bb1170
  %i1187 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1188 = load ptr, ptr %i1187, align 8
  %i1189 = getelementptr inbounds %struct.bz_stream, ptr %i1188, i32 0, i32 1
  %i1190 = load i32, ptr %i1189, align 8
  %i1191 = icmp eq i32 %i1190, 0
  br i1 %i1191, label %bb4780, label %bb1193

bb1193:                                           ; preds = %bb1186
  %i1194 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1195 = load i32, ptr %i1194, align 8
  %i1196 = shl i32 %i1195, 8
  %i1197 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1198 = load ptr, ptr %i1197, align 8
  %i1199 = getelementptr inbounds %struct.bz_stream, ptr %i1198, i32 0, i32 0
  %i1200 = load ptr, ptr %i1199, align 8
  %i1201 = load i8, ptr %i1200, align 1
  %i1202 = zext i8 %i1201 to i32
  %i1203 = or i32 %i1196, %i1202
  %i1204 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i1203, ptr %i1204, align 8
  %i1205 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1206 = load i32, ptr %i1205, align 4
  %i1207 = add nsw i32 %i1206, 8
  store i32 %i1207, ptr %i1205, align 4
  %i1208 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1209 = load ptr, ptr %i1208, align 8
  %i1210 = getelementptr inbounds %struct.bz_stream, ptr %i1209, i32 0, i32 0
  %i1211 = load ptr, ptr %i1210, align 8
  %i1212 = getelementptr inbounds i8, ptr %i1211, i32 1
  store ptr %i1212, ptr %i1210, align 8
  %i1213 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1214 = load ptr, ptr %i1213, align 8
  %i1215 = getelementptr inbounds %struct.bz_stream, ptr %i1214, i32 0, i32 1
  %i1216 = load i32, ptr %i1215, align 8
  %i1217 = add i32 %i1216, -1
  store i32 %i1217, ptr %i1215, align 8
  %i1218 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1219 = load ptr, ptr %i1218, align 8
  %i1220 = getelementptr inbounds %struct.bz_stream, ptr %i1219, i32 0, i32 2
  %i1221 = load i32, ptr %i1220, align 4
  %i1222 = add i32 %i1221, 1
  store i32 %i1222, ptr %i1220, align 4
  %i1223 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1224 = load ptr, ptr %i1223, align 8
  %i1225 = getelementptr inbounds %struct.bz_stream, ptr %i1224, i32 0, i32 2
  %i1226 = load i32, ptr %i1225, align 4
  %i1227 = icmp eq i32 %i1226, 0
  br i1 %i1227, label %bb1228, label %bb1234

bb1228:                                           ; preds = %bb1193
  %i1229 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1230 = load ptr, ptr %i1229, align 8
  %i1231 = getelementptr inbounds %struct.bz_stream, ptr %i1230, i32 0, i32 3
  %i1232 = load i32, ptr %i1231, align 8
  %i1233 = add i32 %i1232, 1
  store i32 %i1233, ptr %i1231, align 8
  br label %bb1234

bb1234:                                           ; preds = %bb1228, %bb1193
  br label %bb1170

bb1239:                                           ; preds = %bb1174
  %i1240 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 11
  %i1241 = load i32, ptr %i1240, align 8
  %i1242 = add nsw i32 %i1241, 1
  store i32 %i1242, ptr %i1240, align 8
  %i1243 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 12
  %i1244 = load i32, ptr %i1243, align 4
  %i1245 = icmp sge i32 %i1244, 2
  br i1 %i1245, label %bb1246, label %bb1251

bb1246:                                           ; preds = %bb1239
  %i1247 = load ptr, ptr @stderr, align 8
  %i1248 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 11
  %i1249 = load i32, ptr %i1248, align 8
  %i1250 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i1247, ptr noundef @.str, i32 noundef %i1249) #3
  br label %bb1251

bb1251:                                           ; preds = %bb1246, %bb1239
  %i1252 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 23
  store i32 0, ptr %i1252, align 8
  br label %bb1253

bb1253:                                           ; preds = %bb1251, %bb399
  %i1254 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 20, ptr %i1254, align 8
  br label %bb1255

bb1255:                                           ; preds = %bb1319, %bb1253
  %i1256 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1257 = load i32, ptr %i1256, align 4
  %i1258 = icmp sge i32 %i1257, 8
  br i1 %i1258, label %bb1259, label %bb1271

bb1259:                                           ; preds = %bb1255
  %i1260 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1261 = load i32, ptr %i1260, align 8
  %i1262 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1263 = load i32, ptr %i1262, align 4
  %i1264 = sub nsw i32 %i1263, 8
  %i1265 = lshr i32 %i1261, %i1264
  %i1266 = and i32 %i1265, 255
  %i1267 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1268 = load i32, ptr %i1267, align 4
  %i1269 = sub nsw i32 %i1268, 8
  store i32 %i1269, ptr %i1267, align 4
  %i1270 = trunc i32 %i1266 to i8
  %i1321 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 23
  %i1322 = load i32, ptr %i1321, align 8
  %i1323 = shl i32 %i1322, 8
  %i1324 = zext i8 %i1270 to i32
  %i1325 = or i32 %i1323, %i1324
  %i1326 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 23
  store i32 %i1325, ptr %i1326, align 8
  br label %bb1327

bb1271:                                           ; preds = %bb1255
  %i1272 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1273 = load ptr, ptr %i1272, align 8
  %i1274 = getelementptr inbounds %struct.bz_stream, ptr %i1273, i32 0, i32 1
  %i1275 = load i32, ptr %i1274, align 8
  %i1276 = icmp eq i32 %i1275, 0
  br i1 %i1276, label %bb4780, label %bb1278

bb1278:                                           ; preds = %bb1271
  %i1279 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1280 = load i32, ptr %i1279, align 8
  %i1281 = shl i32 %i1280, 8
  %i1282 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1283 = load ptr, ptr %i1282, align 8
  %i1284 = getelementptr inbounds %struct.bz_stream, ptr %i1283, i32 0, i32 0
  %i1285 = load ptr, ptr %i1284, align 8
  %i1286 = load i8, ptr %i1285, align 1
  %i1287 = zext i8 %i1286 to i32
  %i1288 = or i32 %i1281, %i1287
  %i1289 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i1288, ptr %i1289, align 8
  %i1290 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1291 = load i32, ptr %i1290, align 4
  %i1292 = add nsw i32 %i1291, 8
  store i32 %i1292, ptr %i1290, align 4
  %i1293 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1294 = load ptr, ptr %i1293, align 8
  %i1295 = getelementptr inbounds %struct.bz_stream, ptr %i1294, i32 0, i32 0
  %i1296 = load ptr, ptr %i1295, align 8
  %i1297 = getelementptr inbounds i8, ptr %i1296, i32 1
  store ptr %i1297, ptr %i1295, align 8
  %i1298 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1299 = load ptr, ptr %i1298, align 8
  %i1300 = getelementptr inbounds %struct.bz_stream, ptr %i1299, i32 0, i32 1
  %i1301 = load i32, ptr %i1300, align 8
  %i1302 = add i32 %i1301, -1
  store i32 %i1302, ptr %i1300, align 8
  %i1303 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1304 = load ptr, ptr %i1303, align 8
  %i1305 = getelementptr inbounds %struct.bz_stream, ptr %i1304, i32 0, i32 2
  %i1306 = load i32, ptr %i1305, align 4
  %i1307 = add i32 %i1306, 1
  store i32 %i1307, ptr %i1305, align 4
  %i1308 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1309 = load ptr, ptr %i1308, align 8
  %i1310 = getelementptr inbounds %struct.bz_stream, ptr %i1309, i32 0, i32 2
  %i1311 = load i32, ptr %i1310, align 4
  %i1312 = icmp eq i32 %i1311, 0
  br i1 %i1312, label %bb1313, label %bb1319

bb1313:                                           ; preds = %bb1278
  %i1314 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1315 = load ptr, ptr %i1314, align 8
  %i1316 = getelementptr inbounds %struct.bz_stream, ptr %i1315, i32 0, i32 3
  %i1317 = load i32, ptr %i1316, align 8
  %i1318 = add i32 %i1317, 1
  store i32 %i1318, ptr %i1316, align 8
  br label %bb1319

bb1319:                                           ; preds = %bb1313, %bb1278
  br label %bb1255

bb1327:                                           ; preds = %bb1259, %bb399
  %i1328 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 21, ptr %i1328, align 8
  br label %bb1329

bb1329:                                           ; preds = %bb1393, %bb1327
  %i1330 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1331 = load i32, ptr %i1330, align 4
  %i1332 = icmp sge i32 %i1331, 8
  br i1 %i1332, label %bb1333, label %bb1345

bb1333:                                           ; preds = %bb1329
  %i1334 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1335 = load i32, ptr %i1334, align 8
  %i1336 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1337 = load i32, ptr %i1336, align 4
  %i1338 = sub nsw i32 %i1337, 8
  %i1339 = lshr i32 %i1335, %i1338
  %i1340 = and i32 %i1339, 255
  %i1341 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1342 = load i32, ptr %i1341, align 4
  %i1343 = sub nsw i32 %i1342, 8
  store i32 %i1343, ptr %i1341, align 4
  %i1344 = trunc i32 %i1340 to i8
  %i1395 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 23
  %i1396 = load i32, ptr %i1395, align 8
  %i1397 = shl i32 %i1396, 8
  %i1398 = zext i8 %i1344 to i32
  %i1399 = or i32 %i1397, %i1398
  %i1400 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 23
  store i32 %i1399, ptr %i1400, align 8
  br label %bb1401

bb1345:                                           ; preds = %bb1329
  %i1346 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1347 = load ptr, ptr %i1346, align 8
  %i1348 = getelementptr inbounds %struct.bz_stream, ptr %i1347, i32 0, i32 1
  %i1349 = load i32, ptr %i1348, align 8
  %i1350 = icmp eq i32 %i1349, 0
  br i1 %i1350, label %bb4780, label %bb1352

bb1352:                                           ; preds = %bb1345
  %i1353 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1354 = load i32, ptr %i1353, align 8
  %i1355 = shl i32 %i1354, 8
  %i1356 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1357 = load ptr, ptr %i1356, align 8
  %i1358 = getelementptr inbounds %struct.bz_stream, ptr %i1357, i32 0, i32 0
  %i1359 = load ptr, ptr %i1358, align 8
  %i1360 = load i8, ptr %i1359, align 1
  %i1361 = zext i8 %i1360 to i32
  %i1362 = or i32 %i1355, %i1361
  %i1363 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i1362, ptr %i1363, align 8
  %i1364 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1365 = load i32, ptr %i1364, align 4
  %i1366 = add nsw i32 %i1365, 8
  store i32 %i1366, ptr %i1364, align 4
  %i1367 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1368 = load ptr, ptr %i1367, align 8
  %i1369 = getelementptr inbounds %struct.bz_stream, ptr %i1368, i32 0, i32 0
  %i1370 = load ptr, ptr %i1369, align 8
  %i1371 = getelementptr inbounds i8, ptr %i1370, i32 1
  store ptr %i1371, ptr %i1369, align 8
  %i1372 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1373 = load ptr, ptr %i1372, align 8
  %i1374 = getelementptr inbounds %struct.bz_stream, ptr %i1373, i32 0, i32 1
  %i1375 = load i32, ptr %i1374, align 8
  %i1376 = add i32 %i1375, -1
  store i32 %i1376, ptr %i1374, align 8
  %i1377 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1378 = load ptr, ptr %i1377, align 8
  %i1379 = getelementptr inbounds %struct.bz_stream, ptr %i1378, i32 0, i32 2
  %i1380 = load i32, ptr %i1379, align 4
  %i1381 = add i32 %i1380, 1
  store i32 %i1381, ptr %i1379, align 4
  %i1382 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1383 = load ptr, ptr %i1382, align 8
  %i1384 = getelementptr inbounds %struct.bz_stream, ptr %i1383, i32 0, i32 2
  %i1385 = load i32, ptr %i1384, align 4
  %i1386 = icmp eq i32 %i1385, 0
  br i1 %i1386, label %bb1387, label %bb1393

bb1387:                                           ; preds = %bb1352
  %i1388 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1389 = load ptr, ptr %i1388, align 8
  %i1390 = getelementptr inbounds %struct.bz_stream, ptr %i1389, i32 0, i32 3
  %i1391 = load i32, ptr %i1390, align 8
  %i1392 = add i32 %i1391, 1
  store i32 %i1392, ptr %i1390, align 8
  br label %bb1393

bb1393:                                           ; preds = %bb1387, %bb1352
  br label %bb1329

bb1401:                                           ; preds = %bb1333, %bb399
  %i1402 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 22, ptr %i1402, align 8
  br label %bb1403

bb1403:                                           ; preds = %bb1467, %bb1401
  %i1404 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1405 = load i32, ptr %i1404, align 4
  %i1406 = icmp sge i32 %i1405, 8
  br i1 %i1406, label %bb1407, label %bb1419

bb1407:                                           ; preds = %bb1403
  %i1408 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1409 = load i32, ptr %i1408, align 8
  %i1410 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1411 = load i32, ptr %i1410, align 4
  %i1412 = sub nsw i32 %i1411, 8
  %i1413 = lshr i32 %i1409, %i1412
  %i1414 = and i32 %i1413, 255
  %i1415 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1416 = load i32, ptr %i1415, align 4
  %i1417 = sub nsw i32 %i1416, 8
  store i32 %i1417, ptr %i1415, align 4
  %i1418 = trunc i32 %i1414 to i8
  %i1469 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 23
  %i1470 = load i32, ptr %i1469, align 8
  %i1471 = shl i32 %i1470, 8
  %i1472 = zext i8 %i1418 to i32
  %i1473 = or i32 %i1471, %i1472
  %i1474 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 23
  store i32 %i1473, ptr %i1474, align 8
  br label %bb1475

bb1419:                                           ; preds = %bb1403
  %i1420 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1421 = load ptr, ptr %i1420, align 8
  %i1422 = getelementptr inbounds %struct.bz_stream, ptr %i1421, i32 0, i32 1
  %i1423 = load i32, ptr %i1422, align 8
  %i1424 = icmp eq i32 %i1423, 0
  br i1 %i1424, label %bb4780, label %bb1426

bb1426:                                           ; preds = %bb1419
  %i1427 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1428 = load i32, ptr %i1427, align 8
  %i1429 = shl i32 %i1428, 8
  %i1430 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1431 = load ptr, ptr %i1430, align 8
  %i1432 = getelementptr inbounds %struct.bz_stream, ptr %i1431, i32 0, i32 0
  %i1433 = load ptr, ptr %i1432, align 8
  %i1434 = load i8, ptr %i1433, align 1
  %i1435 = zext i8 %i1434 to i32
  %i1436 = or i32 %i1429, %i1435
  %i1437 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i1436, ptr %i1437, align 8
  %i1438 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1439 = load i32, ptr %i1438, align 4
  %i1440 = add nsw i32 %i1439, 8
  store i32 %i1440, ptr %i1438, align 4
  %i1441 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1442 = load ptr, ptr %i1441, align 8
  %i1443 = getelementptr inbounds %struct.bz_stream, ptr %i1442, i32 0, i32 0
  %i1444 = load ptr, ptr %i1443, align 8
  %i1445 = getelementptr inbounds i8, ptr %i1444, i32 1
  store ptr %i1445, ptr %i1443, align 8
  %i1446 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1447 = load ptr, ptr %i1446, align 8
  %i1448 = getelementptr inbounds %struct.bz_stream, ptr %i1447, i32 0, i32 1
  %i1449 = load i32, ptr %i1448, align 8
  %i1450 = add i32 %i1449, -1
  store i32 %i1450, ptr %i1448, align 8
  %i1451 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1452 = load ptr, ptr %i1451, align 8
  %i1453 = getelementptr inbounds %struct.bz_stream, ptr %i1452, i32 0, i32 2
  %i1454 = load i32, ptr %i1453, align 4
  %i1455 = add i32 %i1454, 1
  store i32 %i1455, ptr %i1453, align 4
  %i1456 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1457 = load ptr, ptr %i1456, align 8
  %i1458 = getelementptr inbounds %struct.bz_stream, ptr %i1457, i32 0, i32 2
  %i1459 = load i32, ptr %i1458, align 4
  %i1460 = icmp eq i32 %i1459, 0
  br i1 %i1460, label %bb1461, label %bb1467

bb1461:                                           ; preds = %bb1426
  %i1462 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1463 = load ptr, ptr %i1462, align 8
  %i1464 = getelementptr inbounds %struct.bz_stream, ptr %i1463, i32 0, i32 3
  %i1465 = load i32, ptr %i1464, align 8
  %i1466 = add i32 %i1465, 1
  store i32 %i1466, ptr %i1464, align 8
  br label %bb1467

bb1467:                                           ; preds = %bb1461, %bb1426
  br label %bb1403

bb1475:                                           ; preds = %bb1407, %bb399
  %i1476 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 23, ptr %i1476, align 8
  br label %bb1477

bb1477:                                           ; preds = %bb1541, %bb1475
  %i1478 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1479 = load i32, ptr %i1478, align 4
  %i1480 = icmp sge i32 %i1479, 8
  br i1 %i1480, label %bb1481, label %bb1493

bb1481:                                           ; preds = %bb1477
  %i1482 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1483 = load i32, ptr %i1482, align 8
  %i1484 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1485 = load i32, ptr %i1484, align 4
  %i1486 = sub nsw i32 %i1485, 8
  %i1487 = lshr i32 %i1483, %i1486
  %i1488 = and i32 %i1487, 255
  %i1489 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1490 = load i32, ptr %i1489, align 4
  %i1491 = sub nsw i32 %i1490, 8
  store i32 %i1491, ptr %i1489, align 4
  %i1492 = trunc i32 %i1488 to i8
  %i1543 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 23
  %i1544 = load i32, ptr %i1543, align 8
  %i1545 = shl i32 %i1544, 8
  %i1546 = zext i8 %i1492 to i32
  %i1547 = or i32 %i1545, %i1546
  %i1548 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 23
  store i32 %i1547, ptr %i1548, align 8
  br label %bb1549

bb1493:                                           ; preds = %bb1477
  %i1494 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1495 = load ptr, ptr %i1494, align 8
  %i1496 = getelementptr inbounds %struct.bz_stream, ptr %i1495, i32 0, i32 1
  %i1497 = load i32, ptr %i1496, align 8
  %i1498 = icmp eq i32 %i1497, 0
  br i1 %i1498, label %bb4780, label %bb1500

bb1500:                                           ; preds = %bb1493
  %i1501 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1502 = load i32, ptr %i1501, align 8
  %i1503 = shl i32 %i1502, 8
  %i1504 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1505 = load ptr, ptr %i1504, align 8
  %i1506 = getelementptr inbounds %struct.bz_stream, ptr %i1505, i32 0, i32 0
  %i1507 = load ptr, ptr %i1506, align 8
  %i1508 = load i8, ptr %i1507, align 1
  %i1509 = zext i8 %i1508 to i32
  %i1510 = or i32 %i1503, %i1509
  %i1511 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i1510, ptr %i1511, align 8
  %i1512 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1513 = load i32, ptr %i1512, align 4
  %i1514 = add nsw i32 %i1513, 8
  store i32 %i1514, ptr %i1512, align 4
  %i1515 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1516 = load ptr, ptr %i1515, align 8
  %i1517 = getelementptr inbounds %struct.bz_stream, ptr %i1516, i32 0, i32 0
  %i1518 = load ptr, ptr %i1517, align 8
  %i1519 = getelementptr inbounds i8, ptr %i1518, i32 1
  store ptr %i1519, ptr %i1517, align 8
  %i1520 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1521 = load ptr, ptr %i1520, align 8
  %i1522 = getelementptr inbounds %struct.bz_stream, ptr %i1521, i32 0, i32 1
  %i1523 = load i32, ptr %i1522, align 8
  %i1524 = add i32 %i1523, -1
  store i32 %i1524, ptr %i1522, align 8
  %i1525 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1526 = load ptr, ptr %i1525, align 8
  %i1527 = getelementptr inbounds %struct.bz_stream, ptr %i1526, i32 0, i32 2
  %i1528 = load i32, ptr %i1527, align 4
  %i1529 = add i32 %i1528, 1
  store i32 %i1529, ptr %i1527, align 4
  %i1530 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1531 = load ptr, ptr %i1530, align 8
  %i1532 = getelementptr inbounds %struct.bz_stream, ptr %i1531, i32 0, i32 2
  %i1533 = load i32, ptr %i1532, align 4
  %i1534 = icmp eq i32 %i1533, 0
  br i1 %i1534, label %bb1535, label %bb1541

bb1535:                                           ; preds = %bb1500
  %i1536 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1537 = load ptr, ptr %i1536, align 8
  %i1538 = getelementptr inbounds %struct.bz_stream, ptr %i1537, i32 0, i32 3
  %i1539 = load i32, ptr %i1538, align 8
  %i1540 = add i32 %i1539, 1
  store i32 %i1540, ptr %i1538, align 8
  br label %bb1541

bb1541:                                           ; preds = %bb1535, %bb1500
  br label %bb1477

bb1549:                                           ; preds = %bb1481, %bb399
  %i1550 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 24, ptr %i1550, align 8
  br label %bb1551

bb1551:                                           ; preds = %bb1616, %bb1549
  %i1552 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1553 = load i32, ptr %i1552, align 4
  %i1554 = icmp sge i32 %i1553, 1
  br i1 %i1554, label %bb1555, label %bb1568

bb1555:                                           ; preds = %bb1551
  %i1556 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1557 = load i32, ptr %i1556, align 8
  %i1558 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1559 = load i32, ptr %i1558, align 4
  %i1560 = sub nsw i32 %i1559, 1
  %i1561 = lshr i32 %i1557, %i1560
  %i1562 = and i32 %i1561, 1
  %i1563 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1564 = load i32, ptr %i1563, align 4
  %i1565 = sub nsw i32 %i1564, 1
  store i32 %i1565, ptr %i1563, align 4
  %i1566 = trunc i32 %i1562 to i8
  %i1567 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 4
  store i8 %i1566, ptr %i1567, align 4
  %i1618 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 13
  store i32 0, ptr %i1618, align 8
  br label %bb1619

bb1568:                                           ; preds = %bb1551
  %i1569 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1570 = load ptr, ptr %i1569, align 8
  %i1571 = getelementptr inbounds %struct.bz_stream, ptr %i1570, i32 0, i32 1
  %i1572 = load i32, ptr %i1571, align 8
  %i1573 = icmp eq i32 %i1572, 0
  br i1 %i1573, label %bb4780, label %bb1575

bb1575:                                           ; preds = %bb1568
  %i1576 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1577 = load i32, ptr %i1576, align 8
  %i1578 = shl i32 %i1577, 8
  %i1579 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1580 = load ptr, ptr %i1579, align 8
  %i1581 = getelementptr inbounds %struct.bz_stream, ptr %i1580, i32 0, i32 0
  %i1582 = load ptr, ptr %i1581, align 8
  %i1583 = load i8, ptr %i1582, align 1
  %i1584 = zext i8 %i1583 to i32
  %i1585 = or i32 %i1578, %i1584
  %i1586 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i1585, ptr %i1586, align 8
  %i1587 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1588 = load i32, ptr %i1587, align 4
  %i1589 = add nsw i32 %i1588, 8
  store i32 %i1589, ptr %i1587, align 4
  %i1590 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1591 = load ptr, ptr %i1590, align 8
  %i1592 = getelementptr inbounds %struct.bz_stream, ptr %i1591, i32 0, i32 0
  %i1593 = load ptr, ptr %i1592, align 8
  %i1594 = getelementptr inbounds i8, ptr %i1593, i32 1
  store ptr %i1594, ptr %i1592, align 8
  %i1595 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1596 = load ptr, ptr %i1595, align 8
  %i1597 = getelementptr inbounds %struct.bz_stream, ptr %i1596, i32 0, i32 1
  %i1598 = load i32, ptr %i1597, align 8
  %i1599 = add i32 %i1598, -1
  store i32 %i1599, ptr %i1597, align 8
  %i1600 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1601 = load ptr, ptr %i1600, align 8
  %i1602 = getelementptr inbounds %struct.bz_stream, ptr %i1601, i32 0, i32 2
  %i1603 = load i32, ptr %i1602, align 4
  %i1604 = add i32 %i1603, 1
  store i32 %i1604, ptr %i1602, align 4
  %i1605 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1606 = load ptr, ptr %i1605, align 8
  %i1607 = getelementptr inbounds %struct.bz_stream, ptr %i1606, i32 0, i32 2
  %i1608 = load i32, ptr %i1607, align 4
  %i1609 = icmp eq i32 %i1608, 0
  br i1 %i1609, label %bb1610, label %bb1616

bb1610:                                           ; preds = %bb1575
  %i1611 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1612 = load ptr, ptr %i1611, align 8
  %i1613 = getelementptr inbounds %struct.bz_stream, ptr %i1612, i32 0, i32 3
  %i1614 = load i32, ptr %i1613, align 8
  %i1615 = add i32 %i1614, 1
  store i32 %i1615, ptr %i1613, align 8
  br label %bb1616

bb1616:                                           ; preds = %bb1610, %bb1575
  br label %bb1551

bb1619:                                           ; preds = %bb1555, %bb399
  %i1620 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 25, ptr %i1620, align 8
  br label %bb1621

bb1621:                                           ; preds = %bb1685, %bb1619
  %i1622 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1623 = load i32, ptr %i1622, align 4
  %i1624 = icmp sge i32 %i1623, 8
  br i1 %i1624, label %bb1625, label %bb1637

bb1625:                                           ; preds = %bb1621
  %i1626 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1627 = load i32, ptr %i1626, align 8
  %i1628 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1629 = load i32, ptr %i1628, align 4
  %i1630 = sub nsw i32 %i1629, 8
  %i1631 = lshr i32 %i1627, %i1630
  %i1632 = and i32 %i1631, 255
  %i1633 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1634 = load i32, ptr %i1633, align 4
  %i1635 = sub nsw i32 %i1634, 8
  store i32 %i1635, ptr %i1633, align 4
  %i1636 = trunc i32 %i1632 to i8
  %i1687 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 13
  %i1688 = load i32, ptr %i1687, align 8
  %i1689 = shl i32 %i1688, 8
  %i1690 = zext i8 %i1636 to i32
  %i1691 = or i32 %i1689, %i1690
  %i1692 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 13
  store i32 %i1691, ptr %i1692, align 8
  br label %bb1693

bb1637:                                           ; preds = %bb1621
  %i1638 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1639 = load ptr, ptr %i1638, align 8
  %i1640 = getelementptr inbounds %struct.bz_stream, ptr %i1639, i32 0, i32 1
  %i1641 = load i32, ptr %i1640, align 8
  %i1642 = icmp eq i32 %i1641, 0
  br i1 %i1642, label %bb4780, label %bb1644

bb1644:                                           ; preds = %bb1637
  %i1645 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1646 = load i32, ptr %i1645, align 8
  %i1647 = shl i32 %i1646, 8
  %i1648 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1649 = load ptr, ptr %i1648, align 8
  %i1650 = getelementptr inbounds %struct.bz_stream, ptr %i1649, i32 0, i32 0
  %i1651 = load ptr, ptr %i1650, align 8
  %i1652 = load i8, ptr %i1651, align 1
  %i1653 = zext i8 %i1652 to i32
  %i1654 = or i32 %i1647, %i1653
  %i1655 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i1654, ptr %i1655, align 8
  %i1656 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1657 = load i32, ptr %i1656, align 4
  %i1658 = add nsw i32 %i1657, 8
  store i32 %i1658, ptr %i1656, align 4
  %i1659 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1660 = load ptr, ptr %i1659, align 8
  %i1661 = getelementptr inbounds %struct.bz_stream, ptr %i1660, i32 0, i32 0
  %i1662 = load ptr, ptr %i1661, align 8
  %i1663 = getelementptr inbounds i8, ptr %i1662, i32 1
  store ptr %i1663, ptr %i1661, align 8
  %i1664 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1665 = load ptr, ptr %i1664, align 8
  %i1666 = getelementptr inbounds %struct.bz_stream, ptr %i1665, i32 0, i32 1
  %i1667 = load i32, ptr %i1666, align 8
  %i1668 = add i32 %i1667, -1
  store i32 %i1668, ptr %i1666, align 8
  %i1669 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1670 = load ptr, ptr %i1669, align 8
  %i1671 = getelementptr inbounds %struct.bz_stream, ptr %i1670, i32 0, i32 2
  %i1672 = load i32, ptr %i1671, align 4
  %i1673 = add i32 %i1672, 1
  store i32 %i1673, ptr %i1671, align 4
  %i1674 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1675 = load ptr, ptr %i1674, align 8
  %i1676 = getelementptr inbounds %struct.bz_stream, ptr %i1675, i32 0, i32 2
  %i1677 = load i32, ptr %i1676, align 4
  %i1678 = icmp eq i32 %i1677, 0
  br i1 %i1678, label %bb1679, label %bb1685

bb1679:                                           ; preds = %bb1644
  %i1680 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1681 = load ptr, ptr %i1680, align 8
  %i1682 = getelementptr inbounds %struct.bz_stream, ptr %i1681, i32 0, i32 3
  %i1683 = load i32, ptr %i1682, align 8
  %i1684 = add i32 %i1683, 1
  store i32 %i1684, ptr %i1682, align 8
  br label %bb1685

bb1685:                                           ; preds = %bb1679, %bb1644
  br label %bb1621

bb1693:                                           ; preds = %bb1625, %bb399
  %i1694 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 26, ptr %i1694, align 8
  br label %bb1695

bb1695:                                           ; preds = %bb1759, %bb1693
  %i1696 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1697 = load i32, ptr %i1696, align 4
  %i1698 = icmp sge i32 %i1697, 8
  br i1 %i1698, label %bb1699, label %bb1711

bb1699:                                           ; preds = %bb1695
  %i1700 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1701 = load i32, ptr %i1700, align 8
  %i1702 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1703 = load i32, ptr %i1702, align 4
  %i1704 = sub nsw i32 %i1703, 8
  %i1705 = lshr i32 %i1701, %i1704
  %i1706 = and i32 %i1705, 255
  %i1707 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1708 = load i32, ptr %i1707, align 4
  %i1709 = sub nsw i32 %i1708, 8
  store i32 %i1709, ptr %i1707, align 4
  %i1710 = trunc i32 %i1706 to i8
  %i1761 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 13
  %i1762 = load i32, ptr %i1761, align 8
  %i1763 = shl i32 %i1762, 8
  %i1764 = zext i8 %i1710 to i32
  %i1765 = or i32 %i1763, %i1764
  %i1766 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 13
  store i32 %i1765, ptr %i1766, align 8
  br label %bb1767

bb1711:                                           ; preds = %bb1695
  %i1712 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1713 = load ptr, ptr %i1712, align 8
  %i1714 = getelementptr inbounds %struct.bz_stream, ptr %i1713, i32 0, i32 1
  %i1715 = load i32, ptr %i1714, align 8
  %i1716 = icmp eq i32 %i1715, 0
  br i1 %i1716, label %bb4780, label %bb1718

bb1718:                                           ; preds = %bb1711
  %i1719 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1720 = load i32, ptr %i1719, align 8
  %i1721 = shl i32 %i1720, 8
  %i1722 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1723 = load ptr, ptr %i1722, align 8
  %i1724 = getelementptr inbounds %struct.bz_stream, ptr %i1723, i32 0, i32 0
  %i1725 = load ptr, ptr %i1724, align 8
  %i1726 = load i8, ptr %i1725, align 1
  %i1727 = zext i8 %i1726 to i32
  %i1728 = or i32 %i1721, %i1727
  %i1729 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i1728, ptr %i1729, align 8
  %i1730 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1731 = load i32, ptr %i1730, align 4
  %i1732 = add nsw i32 %i1731, 8
  store i32 %i1732, ptr %i1730, align 4
  %i1733 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1734 = load ptr, ptr %i1733, align 8
  %i1735 = getelementptr inbounds %struct.bz_stream, ptr %i1734, i32 0, i32 0
  %i1736 = load ptr, ptr %i1735, align 8
  %i1737 = getelementptr inbounds i8, ptr %i1736, i32 1
  store ptr %i1737, ptr %i1735, align 8
  %i1738 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1739 = load ptr, ptr %i1738, align 8
  %i1740 = getelementptr inbounds %struct.bz_stream, ptr %i1739, i32 0, i32 1
  %i1741 = load i32, ptr %i1740, align 8
  %i1742 = add i32 %i1741, -1
  store i32 %i1742, ptr %i1740, align 8
  %i1743 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1744 = load ptr, ptr %i1743, align 8
  %i1745 = getelementptr inbounds %struct.bz_stream, ptr %i1744, i32 0, i32 2
  %i1746 = load i32, ptr %i1745, align 4
  %i1747 = add i32 %i1746, 1
  store i32 %i1747, ptr %i1745, align 4
  %i1748 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1749 = load ptr, ptr %i1748, align 8
  %i1750 = getelementptr inbounds %struct.bz_stream, ptr %i1749, i32 0, i32 2
  %i1751 = load i32, ptr %i1750, align 4
  %i1752 = icmp eq i32 %i1751, 0
  br i1 %i1752, label %bb1753, label %bb1759

bb1753:                                           ; preds = %bb1718
  %i1754 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1755 = load ptr, ptr %i1754, align 8
  %i1756 = getelementptr inbounds %struct.bz_stream, ptr %i1755, i32 0, i32 3
  %i1757 = load i32, ptr %i1756, align 8
  %i1758 = add i32 %i1757, 1
  store i32 %i1758, ptr %i1756, align 8
  br label %bb1759

bb1759:                                           ; preds = %bb1753, %bb1718
  br label %bb1695

bb1767:                                           ; preds = %bb1699, %bb399
  %i1768 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 27, ptr %i1768, align 8
  br label %bb1769

bb1769:                                           ; preds = %bb1833, %bb1767
  %i1770 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1771 = load i32, ptr %i1770, align 4
  %i1772 = icmp sge i32 %i1771, 8
  br i1 %i1772, label %bb1773, label %bb1785

bb1773:                                           ; preds = %bb1769
  %i1774 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1775 = load i32, ptr %i1774, align 8
  %i1776 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1777 = load i32, ptr %i1776, align 4
  %i1778 = sub nsw i32 %i1777, 8
  %i1779 = lshr i32 %i1775, %i1778
  %i1780 = and i32 %i1779, 255
  %i1781 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1782 = load i32, ptr %i1781, align 4
  %i1783 = sub nsw i32 %i1782, 8
  store i32 %i1783, ptr %i1781, align 4
  %i1784 = trunc i32 %i1780 to i8
  %i1835 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 13
  %i1836 = load i32, ptr %i1835, align 8
  %i1837 = shl i32 %i1836, 8
  %i1838 = zext i8 %i1784 to i32
  %i1839 = or i32 %i1837, %i1838
  %i1840 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 13
  store i32 %i1839, ptr %i1840, align 8
  %i1841 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 13
  %i1842 = load i32, ptr %i1841, align 8
  %i1843 = icmp slt i32 %i1842, 0
  br i1 %i1843, label %bb4780, label %bb1845

bb1785:                                           ; preds = %bb1769
  %i1786 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1787 = load ptr, ptr %i1786, align 8
  %i1788 = getelementptr inbounds %struct.bz_stream, ptr %i1787, i32 0, i32 1
  %i1789 = load i32, ptr %i1788, align 8
  %i1790 = icmp eq i32 %i1789, 0
  br i1 %i1790, label %bb4780, label %bb1792

bb1792:                                           ; preds = %bb1785
  %i1793 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1794 = load i32, ptr %i1793, align 8
  %i1795 = shl i32 %i1794, 8
  %i1796 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1797 = load ptr, ptr %i1796, align 8
  %i1798 = getelementptr inbounds %struct.bz_stream, ptr %i1797, i32 0, i32 0
  %i1799 = load ptr, ptr %i1798, align 8
  %i1800 = load i8, ptr %i1799, align 1
  %i1801 = zext i8 %i1800 to i32
  %i1802 = or i32 %i1795, %i1801
  %i1803 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i1802, ptr %i1803, align 8
  %i1804 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1805 = load i32, ptr %i1804, align 4
  %i1806 = add nsw i32 %i1805, 8
  store i32 %i1806, ptr %i1804, align 4
  %i1807 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1808 = load ptr, ptr %i1807, align 8
  %i1809 = getelementptr inbounds %struct.bz_stream, ptr %i1808, i32 0, i32 0
  %i1810 = load ptr, ptr %i1809, align 8
  %i1811 = getelementptr inbounds i8, ptr %i1810, i32 1
  store ptr %i1811, ptr %i1809, align 8
  %i1812 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1813 = load ptr, ptr %i1812, align 8
  %i1814 = getelementptr inbounds %struct.bz_stream, ptr %i1813, i32 0, i32 1
  %i1815 = load i32, ptr %i1814, align 8
  %i1816 = add i32 %i1815, -1
  store i32 %i1816, ptr %i1814, align 8
  %i1817 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1818 = load ptr, ptr %i1817, align 8
  %i1819 = getelementptr inbounds %struct.bz_stream, ptr %i1818, i32 0, i32 2
  %i1820 = load i32, ptr %i1819, align 4
  %i1821 = add i32 %i1820, 1
  store i32 %i1821, ptr %i1819, align 4
  %i1822 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1823 = load ptr, ptr %i1822, align 8
  %i1824 = getelementptr inbounds %struct.bz_stream, ptr %i1823, i32 0, i32 2
  %i1825 = load i32, ptr %i1824, align 4
  %i1826 = icmp eq i32 %i1825, 0
  br i1 %i1826, label %bb1827, label %bb1833

bb1827:                                           ; preds = %bb1792
  %i1828 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1829 = load ptr, ptr %i1828, align 8
  %i1830 = getelementptr inbounds %struct.bz_stream, ptr %i1829, i32 0, i32 3
  %i1831 = load i32, ptr %i1830, align 8
  %i1832 = add i32 %i1831, 1
  store i32 %i1832, ptr %i1830, align 8
  br label %bb1833

bb1833:                                           ; preds = %bb1827, %bb1792
  br label %bb1769

bb1845:                                           ; preds = %bb1773
  %i1846 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 13
  %i1847 = load i32, ptr %i1846, align 8
  %i1848 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i1849 = load i32, ptr %i1848, align 8
  %i1850 = mul nsw i32 100000, %i1849
  %i1851 = add nsw i32 10, %i1850
  %i1852 = icmp sgt i32 %i1847, %i1851
  br i1 %i1852, label %bb4780, label %bb1855

bb1855:                                           ; preds = %bb1845, %bb1937
  %.09 = phi i32 [ %i1938, %bb1937 ], [ 0, %bb1845 ]
  %i1856 = icmp slt i32 %.09, 16
  br i1 %i1856, label %bb1858, label %bb1940

bb1858:                                           ; preds = %bb1855, %bb399
  %.110 = phi i32 [ %i401, %bb399 ], [ %.09, %bb1855 ]
  %i1859 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 28, ptr %i1859, align 8
  br label %bb1860

bb1860:                                           ; preds = %bb1924, %bb1858
  %i1861 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1862 = load i32, ptr %i1861, align 4
  %i1863 = icmp sge i32 %i1862, 1
  br i1 %i1863, label %bb1864, label %bb1876

bb1864:                                           ; preds = %bb1860
  %i1865 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1866 = load i32, ptr %i1865, align 8
  %i1867 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1868 = load i32, ptr %i1867, align 4
  %i1869 = sub nsw i32 %i1868, 1
  %i1870 = lshr i32 %i1866, %i1869
  %i1871 = and i32 %i1870, 1
  %i1872 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1873 = load i32, ptr %i1872, align 4
  %i1874 = sub nsw i32 %i1873, 1
  store i32 %i1874, ptr %i1872, align 4
  %i1875 = trunc i32 %i1871 to i8
  %i1926 = zext i8 %i1875 to i32
  %i1927 = icmp eq i32 %i1926, 1
  br i1 %i1927, label %bb1928, label %bb1932

bb1876:                                           ; preds = %bb1860
  %i1877 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1878 = load ptr, ptr %i1877, align 8
  %i1879 = getelementptr inbounds %struct.bz_stream, ptr %i1878, i32 0, i32 1
  %i1880 = load i32, ptr %i1879, align 8
  %i1881 = icmp eq i32 %i1880, 0
  br i1 %i1881, label %bb4780, label %bb1883

bb1883:                                           ; preds = %bb1876
  %i1884 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1885 = load i32, ptr %i1884, align 8
  %i1886 = shl i32 %i1885, 8
  %i1887 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1888 = load ptr, ptr %i1887, align 8
  %i1889 = getelementptr inbounds %struct.bz_stream, ptr %i1888, i32 0, i32 0
  %i1890 = load ptr, ptr %i1889, align 8
  %i1891 = load i8, ptr %i1890, align 1
  %i1892 = zext i8 %i1891 to i32
  %i1893 = or i32 %i1886, %i1892
  %i1894 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i1893, ptr %i1894, align 8
  %i1895 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1896 = load i32, ptr %i1895, align 4
  %i1897 = add nsw i32 %i1896, 8
  store i32 %i1897, ptr %i1895, align 4
  %i1898 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1899 = load ptr, ptr %i1898, align 8
  %i1900 = getelementptr inbounds %struct.bz_stream, ptr %i1899, i32 0, i32 0
  %i1901 = load ptr, ptr %i1900, align 8
  %i1902 = getelementptr inbounds i8, ptr %i1901, i32 1
  store ptr %i1902, ptr %i1900, align 8
  %i1903 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1904 = load ptr, ptr %i1903, align 8
  %i1905 = getelementptr inbounds %struct.bz_stream, ptr %i1904, i32 0, i32 1
  %i1906 = load i32, ptr %i1905, align 8
  %i1907 = add i32 %i1906, -1
  store i32 %i1907, ptr %i1905, align 8
  %i1908 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1909 = load ptr, ptr %i1908, align 8
  %i1910 = getelementptr inbounds %struct.bz_stream, ptr %i1909, i32 0, i32 2
  %i1911 = load i32, ptr %i1910, align 4
  %i1912 = add i32 %i1911, 1
  store i32 %i1912, ptr %i1910, align 4
  %i1913 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1914 = load ptr, ptr %i1913, align 8
  %i1915 = getelementptr inbounds %struct.bz_stream, ptr %i1914, i32 0, i32 2
  %i1916 = load i32, ptr %i1915, align 4
  %i1917 = icmp eq i32 %i1916, 0
  br i1 %i1917, label %bb1918, label %bb1924

bb1918:                                           ; preds = %bb1883
  %i1919 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1920 = load ptr, ptr %i1919, align 8
  %i1921 = getelementptr inbounds %struct.bz_stream, ptr %i1920, i32 0, i32 3
  %i1922 = load i32, ptr %i1921, align 8
  %i1923 = add i32 %i1922, 1
  store i32 %i1923, ptr %i1921, align 8
  br label %bb1924

bb1924:                                           ; preds = %bb1918, %bb1883
  br label %bb1860

bb1928:                                           ; preds = %bb1864
  %i1929 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 29
  %i1930 = sext i32 %.110 to i64
  %i1931 = getelementptr inbounds [16 x i8], ptr %i1929, i64 0, i64 %i1930
  store i8 1, ptr %i1931, align 1
  br label %bb1937

bb1932:                                           ; preds = %bb1864
  %i1933 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 29
  %i1934 = sext i32 %.110 to i64
  %i1935 = getelementptr inbounds [16 x i8], ptr %i1933, i64 0, i64 %i1934
  store i8 0, ptr %i1935, align 1
  br label %bb1937

bb1937:                                           ; preds = %bb1928, %bb1932
  %i1938 = add nsw i32 %.110, 1
  br label %bb1855, !llvm.loop !6

bb1940:                                           ; preds = %bb1855, %bb1942
  %.2 = phi i32 [ %i1947, %bb1942 ], [ 0, %bb1855 ]
  %i1941 = icmp slt i32 %.2, 256
  br i1 %i1941, label %bb1942, label %bb1949

bb1942:                                           ; preds = %bb1940
  %i1943 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 28
  %i1944 = sext i32 %.2 to i64
  %i1945 = getelementptr inbounds [256 x i8], ptr %i1943, i64 0, i64 %i1944
  store i8 0, ptr %i1945, align 1
  %i1947 = add nsw i32 %.2, 1
  br label %bb1940, !llvm.loop !8

bb1949:                                           ; preds = %bb1940, %bb2042
  %.013 = phi i32 [ %.316, %bb2042 ], [ %i403, %bb1940 ]
  %.3 = phi i32 [ %i2043, %bb2042 ], [ 0, %bb1940 ]
  %i1950 = icmp slt i32 %.3, 16
  br i1 %i1950, label %bb1951, label %bb2044

bb1951:                                           ; preds = %bb1949
  %i1952 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 29
  %i1953 = sext i32 %.3 to i64
  %i1954 = getelementptr inbounds [16 x i8], ptr %i1952, i64 0, i64 %i1953
  %i1955 = load i8, ptr %i1954, align 1
  %i1956 = icmp ne i8 %i1955, 0
  br i1 %i1956, label %bb1958, label %bb2042

bb1958:                                           ; preds = %bb1951, %bb2038
  %.114 = phi i32 [ %i2039, %bb2038 ], [ 0, %bb1951 ]
  %.4 = phi i32 [ %.5, %bb2038 ], [ %.3, %bb1951 ]
  %i1959 = icmp slt i32 %.114, 16
  br i1 %i1959, label %bb1961, label %bb2042

bb1961:                                           ; preds = %bb1958, %bb399
  %.215 = phi i32 [ %i403, %bb399 ], [ %.114, %bb1958 ]
  %.5 = phi i32 [ %i401, %bb399 ], [ %.4, %bb1958 ]
  %i1962 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 29, ptr %i1962, align 8
  br label %bb1963

bb1963:                                           ; preds = %bb2027, %bb1961
  %i1964 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1965 = load i32, ptr %i1964, align 4
  %i1966 = icmp sge i32 %i1965, 1
  br i1 %i1966, label %bb1967, label %bb1979

bb1967:                                           ; preds = %bb1963
  %i1968 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1969 = load i32, ptr %i1968, align 8
  %i1970 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1971 = load i32, ptr %i1970, align 4
  %i1972 = sub nsw i32 %i1971, 1
  %i1973 = lshr i32 %i1969, %i1972
  %i1974 = and i32 %i1973, 1
  %i1975 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1976 = load i32, ptr %i1975, align 4
  %i1977 = sub nsw i32 %i1976, 1
  store i32 %i1977, ptr %i1975, align 4
  %i1978 = trunc i32 %i1974 to i8
  %i2029 = zext i8 %i1978 to i32
  %i2030 = icmp eq i32 %i2029, 1
  br i1 %i2030, label %bb2031, label %bb2038

bb1979:                                           ; preds = %bb1963
  %i1980 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1981 = load ptr, ptr %i1980, align 8
  %i1982 = getelementptr inbounds %struct.bz_stream, ptr %i1981, i32 0, i32 1
  %i1983 = load i32, ptr %i1982, align 8
  %i1984 = icmp eq i32 %i1983, 0
  br i1 %i1984, label %bb4780, label %bb1986

bb1986:                                           ; preds = %bb1979
  %i1987 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i1988 = load i32, ptr %i1987, align 8
  %i1989 = shl i32 %i1988, 8
  %i1990 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i1991 = load ptr, ptr %i1990, align 8
  %i1992 = getelementptr inbounds %struct.bz_stream, ptr %i1991, i32 0, i32 0
  %i1993 = load ptr, ptr %i1992, align 8
  %i1994 = load i8, ptr %i1993, align 1
  %i1995 = zext i8 %i1994 to i32
  %i1996 = or i32 %i1989, %i1995
  %i1997 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i1996, ptr %i1997, align 8
  %i1998 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i1999 = load i32, ptr %i1998, align 4
  %i2000 = add nsw i32 %i1999, 8
  store i32 %i2000, ptr %i1998, align 4
  %i2001 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2002 = load ptr, ptr %i2001, align 8
  %i2003 = getelementptr inbounds %struct.bz_stream, ptr %i2002, i32 0, i32 0
  %i2004 = load ptr, ptr %i2003, align 8
  %i2005 = getelementptr inbounds i8, ptr %i2004, i32 1
  store ptr %i2005, ptr %i2003, align 8
  %i2006 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2007 = load ptr, ptr %i2006, align 8
  %i2008 = getelementptr inbounds %struct.bz_stream, ptr %i2007, i32 0, i32 1
  %i2009 = load i32, ptr %i2008, align 8
  %i2010 = add i32 %i2009, -1
  store i32 %i2010, ptr %i2008, align 8
  %i2011 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2012 = load ptr, ptr %i2011, align 8
  %i2013 = getelementptr inbounds %struct.bz_stream, ptr %i2012, i32 0, i32 2
  %i2014 = load i32, ptr %i2013, align 4
  %i2015 = add i32 %i2014, 1
  store i32 %i2015, ptr %i2013, align 4
  %i2016 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2017 = load ptr, ptr %i2016, align 8
  %i2018 = getelementptr inbounds %struct.bz_stream, ptr %i2017, i32 0, i32 2
  %i2019 = load i32, ptr %i2018, align 4
  %i2020 = icmp eq i32 %i2019, 0
  br i1 %i2020, label %bb2021, label %bb2027

bb2021:                                           ; preds = %bb1986
  %i2022 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2023 = load ptr, ptr %i2022, align 8
  %i2024 = getelementptr inbounds %struct.bz_stream, ptr %i2023, i32 0, i32 3
  %i2025 = load i32, ptr %i2024, align 8
  %i2026 = add i32 %i2025, 1
  store i32 %i2026, ptr %i2024, align 8
  br label %bb2027

bb2027:                                           ; preds = %bb2021, %bb1986
  br label %bb1963

bb2031:                                           ; preds = %bb1967
  %i2032 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 28
  %i2033 = mul nsw i32 %.5, 16
  %i2034 = add nsw i32 %i2033, %.215
  %i2035 = sext i32 %i2034 to i64
  %i2036 = getelementptr inbounds [256 x i8], ptr %i2032, i64 0, i64 %i2035
  store i8 1, ptr %i2036, align 1
  br label %bb2038

bb2038:                                           ; preds = %bb1967, %bb2031
  %i2039 = add nsw i32 %.215, 1
  br label %bb1958, !llvm.loop !9

bb2042:                                           ; preds = %bb1951, %bb1958
  %.316 = phi i32 [ %.013, %bb1951 ], [ %.114, %bb1958 ]
  %.6 = phi i32 [ %.3, %bb1951 ], [ %.4, %bb1958 ]
  %i2043 = add nsw i32 %.6, 1
  br label %bb1949, !llvm.loop !10

bb2044:                                           ; preds = %bb1949
  call void @makeMaps_d(ptr noundef %arg)
  %i2045 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 27
  %i2046 = load i32, ptr %i2045, align 8
  %i2047 = icmp eq i32 %i2046, 0
  br i1 %i2047, label %bb4780, label %bb2049

bb2049:                                           ; preds = %bb2044
  %i2050 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 27
  %i2051 = load i32, ptr %i2050, align 8
  %i2052 = add nsw i32 %i2051, 2
  br label %bb2053

bb2053:                                           ; preds = %bb2049, %bb399
  %.061 = phi i32 [ %i407, %bb399 ], [ %i2052, %bb2049 ]
  %.417 = phi i32 [ %i403, %bb399 ], [ %.013, %bb2049 ]
  %.7 = phi i32 [ %i401, %bb399 ], [ %.3, %bb2049 ]
  %i2054 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 30, ptr %i2054, align 8
  br label %bb2055

bb2055:                                           ; preds = %bb2118, %bb2053
  %i2056 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2057 = load i32, ptr %i2056, align 4
  %i2058 = icmp sge i32 %i2057, 3
  br i1 %i2058, label %bb2059, label %bb2070

bb2059:                                           ; preds = %bb2055
  %i2060 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2061 = load i32, ptr %i2060, align 8
  %i2062 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2063 = load i32, ptr %i2062, align 4
  %i2064 = sub nsw i32 %i2063, 3
  %i2065 = lshr i32 %i2061, %i2064
  %i2066 = and i32 %i2065, 7
  %i2067 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2068 = load i32, ptr %i2067, align 4
  %i2069 = sub nsw i32 %i2068, 3
  store i32 %i2069, ptr %i2067, align 4
  %i2120 = icmp slt i32 %i2066, 2
  %i2122 = icmp sgt i32 %i2066, 6
  %or.cond = or i1 %i2120, %i2122
  br i1 %or.cond, label %bb4780, label %bb2125

bb2070:                                           ; preds = %bb2055
  %i2071 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2072 = load ptr, ptr %i2071, align 8
  %i2073 = getelementptr inbounds %struct.bz_stream, ptr %i2072, i32 0, i32 1
  %i2074 = load i32, ptr %i2073, align 8
  %i2075 = icmp eq i32 %i2074, 0
  br i1 %i2075, label %bb4780, label %bb2077

bb2077:                                           ; preds = %bb2070
  %i2078 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2079 = load i32, ptr %i2078, align 8
  %i2080 = shl i32 %i2079, 8
  %i2081 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2082 = load ptr, ptr %i2081, align 8
  %i2083 = getelementptr inbounds %struct.bz_stream, ptr %i2082, i32 0, i32 0
  %i2084 = load ptr, ptr %i2083, align 8
  %i2085 = load i8, ptr %i2084, align 1
  %i2086 = zext i8 %i2085 to i32
  %i2087 = or i32 %i2080, %i2086
  %i2088 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i2087, ptr %i2088, align 8
  %i2089 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2090 = load i32, ptr %i2089, align 4
  %i2091 = add nsw i32 %i2090, 8
  store i32 %i2091, ptr %i2089, align 4
  %i2092 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2093 = load ptr, ptr %i2092, align 8
  %i2094 = getelementptr inbounds %struct.bz_stream, ptr %i2093, i32 0, i32 0
  %i2095 = load ptr, ptr %i2094, align 8
  %i2096 = getelementptr inbounds i8, ptr %i2095, i32 1
  store ptr %i2096, ptr %i2094, align 8
  %i2097 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2098 = load ptr, ptr %i2097, align 8
  %i2099 = getelementptr inbounds %struct.bz_stream, ptr %i2098, i32 0, i32 1
  %i2100 = load i32, ptr %i2099, align 8
  %i2101 = add i32 %i2100, -1
  store i32 %i2101, ptr %i2099, align 8
  %i2102 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2103 = load ptr, ptr %i2102, align 8
  %i2104 = getelementptr inbounds %struct.bz_stream, ptr %i2103, i32 0, i32 2
  %i2105 = load i32, ptr %i2104, align 4
  %i2106 = add i32 %i2105, 1
  store i32 %i2106, ptr %i2104, align 4
  %i2107 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2108 = load ptr, ptr %i2107, align 8
  %i2109 = getelementptr inbounds %struct.bz_stream, ptr %i2108, i32 0, i32 2
  %i2110 = load i32, ptr %i2109, align 4
  %i2111 = icmp eq i32 %i2110, 0
  br i1 %i2111, label %bb2112, label %bb2118

bb2112:                                           ; preds = %bb2077
  %i2113 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2114 = load ptr, ptr %i2113, align 8
  %i2115 = getelementptr inbounds %struct.bz_stream, ptr %i2114, i32 0, i32 3
  %i2116 = load i32, ptr %i2115, align 8
  %i2117 = add i32 %i2116, 1
  store i32 %i2117, ptr %i2115, align 8
  br label %bb2118

bb2118:                                           ; preds = %bb2112, %bb2077
  br label %bb2055

bb2125:                                           ; preds = %bb2059, %bb399
  %.084 = phi i32 [ %i409, %bb399 ], [ %i2066, %bb2059 ]
  %.162 = phi i32 [ %i407, %bb399 ], [ %.061, %bb2059 ]
  %.518 = phi i32 [ %i403, %bb399 ], [ %.417, %bb2059 ]
  %.8 = phi i32 [ %i401, %bb399 ], [ %.7, %bb2059 ]
  %i2126 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 31, ptr %i2126, align 8
  br label %bb2127

bb2127:                                           ; preds = %bb2190, %bb2125
  %i2128 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2129 = load i32, ptr %i2128, align 4
  %i2130 = icmp sge i32 %i2129, 15
  br i1 %i2130, label %bb2131, label %bb2142

bb2131:                                           ; preds = %bb2127
  %i2132 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2133 = load i32, ptr %i2132, align 8
  %i2134 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2135 = load i32, ptr %i2134, align 4
  %i2136 = sub nsw i32 %i2135, 15
  %i2137 = lshr i32 %i2133, %i2136
  %i2138 = and i32 %i2137, 32767
  %i2139 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2140 = load i32, ptr %i2139, align 4
  %i2141 = sub nsw i32 %i2140, 15
  store i32 %i2141, ptr %i2139, align 4
  %i2192 = icmp slt i32 %i2138, 1
  br i1 %i2192, label %bb4780, label %bb2195

bb2142:                                           ; preds = %bb2127
  %i2143 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2144 = load ptr, ptr %i2143, align 8
  %i2145 = getelementptr inbounds %struct.bz_stream, ptr %i2144, i32 0, i32 1
  %i2146 = load i32, ptr %i2145, align 8
  %i2147 = icmp eq i32 %i2146, 0
  br i1 %i2147, label %bb4780, label %bb2149

bb2149:                                           ; preds = %bb2142
  %i2150 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2151 = load i32, ptr %i2150, align 8
  %i2152 = shl i32 %i2151, 8
  %i2153 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2154 = load ptr, ptr %i2153, align 8
  %i2155 = getelementptr inbounds %struct.bz_stream, ptr %i2154, i32 0, i32 0
  %i2156 = load ptr, ptr %i2155, align 8
  %i2157 = load i8, ptr %i2156, align 1
  %i2158 = zext i8 %i2157 to i32
  %i2159 = or i32 %i2152, %i2158
  %i2160 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i2159, ptr %i2160, align 8
  %i2161 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2162 = load i32, ptr %i2161, align 4
  %i2163 = add nsw i32 %i2162, 8
  store i32 %i2163, ptr %i2161, align 4
  %i2164 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2165 = load ptr, ptr %i2164, align 8
  %i2166 = getelementptr inbounds %struct.bz_stream, ptr %i2165, i32 0, i32 0
  %i2167 = load ptr, ptr %i2166, align 8
  %i2168 = getelementptr inbounds i8, ptr %i2167, i32 1
  store ptr %i2168, ptr %i2166, align 8
  %i2169 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2170 = load ptr, ptr %i2169, align 8
  %i2171 = getelementptr inbounds %struct.bz_stream, ptr %i2170, i32 0, i32 1
  %i2172 = load i32, ptr %i2171, align 8
  %i2173 = add i32 %i2172, -1
  store i32 %i2173, ptr %i2171, align 8
  %i2174 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2175 = load ptr, ptr %i2174, align 8
  %i2176 = getelementptr inbounds %struct.bz_stream, ptr %i2175, i32 0, i32 2
  %i2177 = load i32, ptr %i2176, align 4
  %i2178 = add i32 %i2177, 1
  store i32 %i2178, ptr %i2176, align 4
  %i2179 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2180 = load ptr, ptr %i2179, align 8
  %i2181 = getelementptr inbounds %struct.bz_stream, ptr %i2180, i32 0, i32 2
  %i2182 = load i32, ptr %i2181, align 4
  %i2183 = icmp eq i32 %i2182, 0
  br i1 %i2183, label %bb2184, label %bb2190

bb2184:                                           ; preds = %bb2149
  %i2185 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2186 = load ptr, ptr %i2185, align 8
  %i2187 = getelementptr inbounds %struct.bz_stream, ptr %i2186, i32 0, i32 3
  %i2188 = load i32, ptr %i2187, align 8
  %i2189 = add i32 %i2188, 1
  store i32 %i2189, ptr %i2187, align 8
  br label %bb2190

bb2190:                                           ; preds = %bb2184, %bb2149
  br label %bb2127

bb2195:                                           ; preds = %bb2131, %bb2283
  %.0106 = phi i32 [ %.2108, %bb2283 ], [ %i2138, %bb2131 ]
  %.185 = phi i32 [ %.387, %bb2283 ], [ %.084, %bb2131 ]
  %.263 = phi i32 [ %.465, %bb2283 ], [ %.162, %bb2131 ]
  %.619 = phi i32 [ %.821, %bb2283 ], [ %.518, %bb2131 ]
  %.9 = phi i32 [ %i2284, %bb2283 ], [ 0, %bb2131 ]
  %i2196 = icmp slt i32 %.9, %.0106
  br i1 %i2196, label %bb2198, label %bb2285

bb2198:                                           ; preds = %bb2270, %bb2195
  %.1107 = phi i32 [ %.0106, %bb2195 ], [ %.2108, %bb2270 ]
  %.286 = phi i32 [ %.185, %bb2195 ], [ %.387, %bb2270 ]
  %.364 = phi i32 [ %.263, %bb2195 ], [ %.465, %bb2270 ]
  %.720 = phi i32 [ 0, %bb2195 ], [ %i2271, %bb2270 ]
  %.10 = phi i32 [ %.9, %bb2195 ], [ %.11, %bb2270 ]
  br label %bb2199

bb2199:                                           ; preds = %bb2198, %bb399
  %.2108 = phi i32 [ %i411, %bb399 ], [ %.1107, %bb2198 ]
  %.387 = phi i32 [ %i409, %bb399 ], [ %.286, %bb2198 ]
  %.465 = phi i32 [ %i407, %bb399 ], [ %.364, %bb2198 ]
  %.821 = phi i32 [ %i403, %bb399 ], [ %.720, %bb2198 ]
  %.11 = phi i32 [ %i401, %bb399 ], [ %.10, %bb2198 ]
  %i2200 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 32, ptr %i2200, align 8
  br label %bb2201

bb2201:                                           ; preds = %bb2265, %bb2199
  %i2202 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2203 = load i32, ptr %i2202, align 4
  %i2204 = icmp sge i32 %i2203, 1
  br i1 %i2204, label %bb2205, label %bb2217

bb2205:                                           ; preds = %bb2201
  %i2206 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2207 = load i32, ptr %i2206, align 8
  %i2208 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2209 = load i32, ptr %i2208, align 4
  %i2210 = sub nsw i32 %i2209, 1
  %i2211 = lshr i32 %i2207, %i2210
  %i2212 = and i32 %i2211, 1
  %i2213 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2214 = load i32, ptr %i2213, align 4
  %i2215 = sub nsw i32 %i2214, 1
  store i32 %i2215, ptr %i2213, align 4
  %i2216 = trunc i32 %i2212 to i8
  %i2267 = zext i8 %i2216 to i32
  %i2268 = icmp eq i32 %i2267, 0
  br i1 %i2268, label %bb2275, label %bb2270

bb2217:                                           ; preds = %bb2201
  %i2218 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2219 = load ptr, ptr %i2218, align 8
  %i2220 = getelementptr inbounds %struct.bz_stream, ptr %i2219, i32 0, i32 1
  %i2221 = load i32, ptr %i2220, align 8
  %i2222 = icmp eq i32 %i2221, 0
  br i1 %i2222, label %bb4780, label %bb2224

bb2224:                                           ; preds = %bb2217
  %i2225 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2226 = load i32, ptr %i2225, align 8
  %i2227 = shl i32 %i2226, 8
  %i2228 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2229 = load ptr, ptr %i2228, align 8
  %i2230 = getelementptr inbounds %struct.bz_stream, ptr %i2229, i32 0, i32 0
  %i2231 = load ptr, ptr %i2230, align 8
  %i2232 = load i8, ptr %i2231, align 1
  %i2233 = zext i8 %i2232 to i32
  %i2234 = or i32 %i2227, %i2233
  %i2235 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i2234, ptr %i2235, align 8
  %i2236 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2237 = load i32, ptr %i2236, align 4
  %i2238 = add nsw i32 %i2237, 8
  store i32 %i2238, ptr %i2236, align 4
  %i2239 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2240 = load ptr, ptr %i2239, align 8
  %i2241 = getelementptr inbounds %struct.bz_stream, ptr %i2240, i32 0, i32 0
  %i2242 = load ptr, ptr %i2241, align 8
  %i2243 = getelementptr inbounds i8, ptr %i2242, i32 1
  store ptr %i2243, ptr %i2241, align 8
  %i2244 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2245 = load ptr, ptr %i2244, align 8
  %i2246 = getelementptr inbounds %struct.bz_stream, ptr %i2245, i32 0, i32 1
  %i2247 = load i32, ptr %i2246, align 8
  %i2248 = add i32 %i2247, -1
  store i32 %i2248, ptr %i2246, align 8
  %i2249 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2250 = load ptr, ptr %i2249, align 8
  %i2251 = getelementptr inbounds %struct.bz_stream, ptr %i2250, i32 0, i32 2
  %i2252 = load i32, ptr %i2251, align 4
  %i2253 = add i32 %i2252, 1
  store i32 %i2253, ptr %i2251, align 4
  %i2254 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2255 = load ptr, ptr %i2254, align 8
  %i2256 = getelementptr inbounds %struct.bz_stream, ptr %i2255, i32 0, i32 2
  %i2257 = load i32, ptr %i2256, align 4
  %i2258 = icmp eq i32 %i2257, 0
  br i1 %i2258, label %bb2259, label %bb2265

bb2259:                                           ; preds = %bb2224
  %i2260 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2261 = load ptr, ptr %i2260, align 8
  %i2262 = getelementptr inbounds %struct.bz_stream, ptr %i2261, i32 0, i32 3
  %i2263 = load i32, ptr %i2262, align 8
  %i2264 = add i32 %i2263, 1
  store i32 %i2264, ptr %i2262, align 8
  br label %bb2265

bb2265:                                           ; preds = %bb2259, %bb2224
  br label %bb2201

bb2270:                                           ; preds = %bb2205
  %i2271 = add nsw i32 %.821, 1
  %i2272 = icmp sge i32 %i2271, %.387
  br i1 %i2272, label %bb4780, label %bb2198

bb2275:                                           ; preds = %bb2205
  %i2276 = icmp slt i32 %.11, 18002
  br i1 %i2276, label %bb2277, label %bb2283

bb2277:                                           ; preds = %bb2275
  %i2278 = trunc i32 %.821 to i8
  %i2279 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 34
  %i2280 = sext i32 %.11 to i64
  %i2281 = getelementptr inbounds [18002 x i8], ptr %i2279, i64 0, i64 %i2280
  store i8 %i2278, ptr %i2281, align 1
  br label %bb2283

bb2283:                                           ; preds = %bb2275, %bb2277
  %i2284 = add nsw i32 %.11, 1
  br label %bb2195, !llvm.loop !11

bb2285:                                           ; preds = %bb2195
  %i2286 = icmp sgt i32 %.0106, 18002
  %spec.select = select i1 %i2286, i32 18002, i32 %.0106
  br label %bb2289

bb2289:                                           ; preds = %bb2292, %bb2285
  %.0367 = phi i8 [ 0, %bb2285 ], [ %i2296, %bb2292 ]
  %i2290 = zext i8 %.0367 to i32
  %i2291 = icmp slt i32 %i2290, %.185
  br i1 %i2291, label %bb2292, label %bb2298

bb2292:                                           ; preds = %bb2289
  %i2293 = zext i8 %.0367 to i64
  %i2294 = getelementptr inbounds [6 x i8], ptr %i, i64 0, i64 %i2293
  store i8 %.0367, ptr %i2294, align 1
  %i2296 = add i8 %.0367, 1
  br label %bb2289, !llvm.loop !12

bb2298:                                           ; preds = %bb2289, %bb2320
  %.12 = phi i32 [ %i2326, %bb2320 ], [ 0, %bb2289 ]
  %i2299 = icmp slt i32 %.12, %spec.select
  br i1 %i2299, label %bb2300, label %bb2328

bb2300:                                           ; preds = %bb2298
  %i2301 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 34
  %i2302 = sext i32 %.12 to i64
  %i2303 = getelementptr inbounds [18002 x i8], ptr %i2301, i64 0, i64 %i2302
  %i2304 = load i8, ptr %i2303, align 1
  %i2305 = zext i8 %i2304 to i64
  %i2306 = getelementptr inbounds [6 x i8], ptr %i, i64 0, i64 %i2305
  %i2307 = load i8, ptr %i2306, align 1
  br label %bb2308

bb2308:                                           ; preds = %bb2311, %bb2300
  %.1368 = phi i8 [ %i2304, %bb2300 ], [ %i2319, %bb2311 ]
  %i2309 = zext i8 %.1368 to i32
  %i2310 = icmp sgt i32 %i2309, 0
  br i1 %i2310, label %bb2311, label %bb2320

bb2311:                                           ; preds = %bb2308
  %i2312 = zext i8 %.1368 to i32
  %i2313 = sub nsw i32 %i2312, 1
  %i2314 = sext i32 %i2313 to i64
  %i2315 = getelementptr inbounds [6 x i8], ptr %i, i64 0, i64 %i2314
  %i2316 = load i8, ptr %i2315, align 1
  %i2317 = zext i8 %.1368 to i64
  %i2318 = getelementptr inbounds [6 x i8], ptr %i, i64 0, i64 %i2317
  store i8 %i2316, ptr %i2318, align 1
  %i2319 = add i8 %.1368, -1
  br label %bb2308, !llvm.loop !13

bb2320:                                           ; preds = %bb2308
  %i2321 = getelementptr inbounds [6 x i8], ptr %i, i64 0, i64 0
  store i8 %i2307, ptr %i2321, align 1
  %i2322 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 33
  %i2323 = sext i32 %.12 to i64
  %i2324 = getelementptr inbounds [18002 x i8], ptr %i2322, i64 0, i64 %i2323
  store i8 %i2307, ptr %i2324, align 1
  %i2326 = add nsw i32 %.12, 1
  br label %bb2298, !llvm.loop !14

bb2328:                                           ; preds = %bb2298, %bb2564
  %.0229 = phi i32 [ %.2231, %bb2564 ], [ %i429, %bb2298 ]
  %.4110 = phi i32 [ %.6112, %bb2564 ], [ %spec.select, %bb2298 ]
  %.488 = phi i32 [ %.690, %bb2564 ], [ %.185, %bb2298 ]
  %.566 = phi i32 [ %.768, %bb2564 ], [ %.263, %bb2298 ]
  %.042 = phi i32 [ %i2565, %bb2564 ], [ 0, %bb2298 ]
  %.922 = phi i32 [ %.1124, %bb2564 ], [ %.619, %bb2298 ]
  %.13 = phi i32 [ %.1511, %bb2564 ], [ %.12, %bb2298 ]
  %i2329 = icmp slt i32 %.042, %.488
  br i1 %i2329, label %bb2331, label %bb2567

bb2331:                                           ; preds = %bb2328, %bb399
  %.1230 = phi i32 [ %i429, %bb399 ], [ %.0229, %bb2328 ]
  %.5111 = phi i32 [ %i411, %bb399 ], [ %.4110, %bb2328 ]
  %.589 = phi i32 [ %i409, %bb399 ], [ %.488, %bb2328 ]
  %.667 = phi i32 [ %i407, %bb399 ], [ %.566, %bb2328 ]
  %.143 = phi i32 [ %i405, %bb399 ], [ %.042, %bb2328 ]
  %.1023 = phi i32 [ %i403, %bb399 ], [ %.922, %bb2328 ]
  %.14 = phi i32 [ %i401, %bb399 ], [ %.13, %bb2328 ]
  %i2332 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 33, ptr %i2332, align 8
  br label %bb2333

bb2333:                                           ; preds = %bb2396, %bb2331
  %i2334 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2335 = load i32, ptr %i2334, align 4
  %i2336 = icmp sge i32 %i2335, 5
  br i1 %i2336, label %bb2337, label %bb2348

bb2337:                                           ; preds = %bb2333
  %i2338 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2339 = load i32, ptr %i2338, align 8
  %i2340 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2341 = load i32, ptr %i2340, align 4
  %i2342 = sub nsw i32 %i2341, 5
  %i2343 = lshr i32 %i2339, %i2342
  %i2344 = and i32 %i2343, 31
  %i2345 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2346 = load i32, ptr %i2345, align 4
  %i2347 = sub nsw i32 %i2346, 5
  store i32 %i2347, ptr %i2345, align 4
  br label %bb2398

bb2348:                                           ; preds = %bb2333
  %i2349 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2350 = load ptr, ptr %i2349, align 8
  %i2351 = getelementptr inbounds %struct.bz_stream, ptr %i2350, i32 0, i32 1
  %i2352 = load i32, ptr %i2351, align 8
  %i2353 = icmp eq i32 %i2352, 0
  br i1 %i2353, label %bb4780, label %bb2355

bb2355:                                           ; preds = %bb2348
  %i2356 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2357 = load i32, ptr %i2356, align 8
  %i2358 = shl i32 %i2357, 8
  %i2359 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2360 = load ptr, ptr %i2359, align 8
  %i2361 = getelementptr inbounds %struct.bz_stream, ptr %i2360, i32 0, i32 0
  %i2362 = load ptr, ptr %i2361, align 8
  %i2363 = load i8, ptr %i2362, align 1
  %i2364 = zext i8 %i2363 to i32
  %i2365 = or i32 %i2358, %i2364
  %i2366 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i2365, ptr %i2366, align 8
  %i2367 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2368 = load i32, ptr %i2367, align 4
  %i2369 = add nsw i32 %i2368, 8
  store i32 %i2369, ptr %i2367, align 4
  %i2370 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2371 = load ptr, ptr %i2370, align 8
  %i2372 = getelementptr inbounds %struct.bz_stream, ptr %i2371, i32 0, i32 0
  %i2373 = load ptr, ptr %i2372, align 8
  %i2374 = getelementptr inbounds i8, ptr %i2373, i32 1
  store ptr %i2374, ptr %i2372, align 8
  %i2375 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2376 = load ptr, ptr %i2375, align 8
  %i2377 = getelementptr inbounds %struct.bz_stream, ptr %i2376, i32 0, i32 1
  %i2378 = load i32, ptr %i2377, align 8
  %i2379 = add i32 %i2378, -1
  store i32 %i2379, ptr %i2377, align 8
  %i2380 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2381 = load ptr, ptr %i2380, align 8
  %i2382 = getelementptr inbounds %struct.bz_stream, ptr %i2381, i32 0, i32 2
  %i2383 = load i32, ptr %i2382, align 4
  %i2384 = add i32 %i2383, 1
  store i32 %i2384, ptr %i2382, align 4
  %i2385 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2386 = load ptr, ptr %i2385, align 8
  %i2387 = getelementptr inbounds %struct.bz_stream, ptr %i2386, i32 0, i32 2
  %i2388 = load i32, ptr %i2387, align 4
  %i2389 = icmp eq i32 %i2388, 0
  br i1 %i2389, label %bb2390, label %bb2396

bb2390:                                           ; preds = %bb2355
  %i2391 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2392 = load ptr, ptr %i2391, align 8
  %i2393 = getelementptr inbounds %struct.bz_stream, ptr %i2392, i32 0, i32 3
  %i2394 = load i32, ptr %i2393, align 8
  %i2395 = add i32 %i2394, 1
  store i32 %i2395, ptr %i2393, align 8
  br label %bb2396

bb2396:                                           ; preds = %bb2390, %bb2355
  br label %bb2333

bb2398:                                           ; preds = %bb2554, %bb2337
  %.2231 = phi i32 [ %.4233, %bb2554 ], [ %i2344, %bb2337 ]
  %.6112 = phi i32 [ %.8114, %bb2554 ], [ %.5111, %bb2337 ]
  %.690 = phi i32 [ %.892, %bb2554 ], [ %.589, %bb2337 ]
  %.768 = phi i32 [ %.970, %bb2554 ], [ %.667, %bb2337 ]
  %.244 = phi i32 [ %.446, %bb2554 ], [ %.143, %bb2337 ]
  %.1124 = phi i32 [ %.1326, %bb2554 ], [ %.1023, %bb2337 ]
  %.1511 = phi i32 [ %i2562, %bb2554 ], [ 0, %bb2337 ]
  %i2399 = icmp slt i32 %.1511, %.768
  br i1 %i2399, label %bb2401, label %bb2564

bb2401:                                           ; preds = %bb2398, %bb2485
  %.3232 = phi i32 [ %.6235, %bb2485 ], [ %.2231, %bb2398 ]
  %.7113 = phi i32 [ %.9115, %bb2485 ], [ %.6112, %bb2398 ]
  %.791 = phi i32 [ %.993, %bb2485 ], [ %.690, %bb2398 ]
  %.869 = phi i32 [ %.1071, %bb2485 ], [ %.768, %bb2398 ]
  %.345 = phi i32 [ %.547, %bb2485 ], [ %.244, %bb2398 ]
  %.1225 = phi i32 [ %.1427, %bb2485 ], [ %.1124, %bb2398 ]
  %.16 = phi i32 [ %.18, %bb2485 ], [ %.1511, %bb2398 ]
  %i2402 = icmp slt i32 %.3232, 1
  %i2404 = icmp sgt i32 %.3232, 20
  %or.cond4806 = or i1 %i2402, %i2404
  br i1 %or.cond4806, label %bb4780, label %bb2407

bb2407:                                           ; preds = %bb2401, %bb399
  %.4233 = phi i32 [ %i429, %bb399 ], [ %.3232, %bb2401 ]
  %.8114 = phi i32 [ %i411, %bb399 ], [ %.7113, %bb2401 ]
  %.892 = phi i32 [ %i409, %bb399 ], [ %.791, %bb2401 ]
  %.970 = phi i32 [ %i407, %bb399 ], [ %.869, %bb2401 ]
  %.446 = phi i32 [ %i405, %bb399 ], [ %.345, %bb2401 ]
  %.1326 = phi i32 [ %i403, %bb399 ], [ %.1225, %bb2401 ]
  %.1712 = phi i32 [ %i401, %bb399 ], [ %.16, %bb2401 ]
  %i2408 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 34, ptr %i2408, align 8
  br label %bb2409

bb2409:                                           ; preds = %bb2473, %bb2407
  %i2410 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2411 = load i32, ptr %i2410, align 4
  %i2412 = icmp sge i32 %i2411, 1
  br i1 %i2412, label %bb2413, label %bb2425

bb2413:                                           ; preds = %bb2409
  %i2414 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2415 = load i32, ptr %i2414, align 8
  %i2416 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2417 = load i32, ptr %i2416, align 4
  %i2418 = sub nsw i32 %i2417, 1
  %i2419 = lshr i32 %i2415, %i2418
  %i2420 = and i32 %i2419, 1
  %i2421 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2422 = load i32, ptr %i2421, align 4
  %i2423 = sub nsw i32 %i2422, 1
  store i32 %i2423, ptr %i2421, align 4
  %i2424 = trunc i32 %i2420 to i8
  %i2475 = zext i8 %i2424 to i32
  %i2476 = icmp eq i32 %i2475, 0
  br i1 %i2476, label %bb2554, label %bb2479

bb2425:                                           ; preds = %bb2409
  %i2426 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2427 = load ptr, ptr %i2426, align 8
  %i2428 = getelementptr inbounds %struct.bz_stream, ptr %i2427, i32 0, i32 1
  %i2429 = load i32, ptr %i2428, align 8
  %i2430 = icmp eq i32 %i2429, 0
  br i1 %i2430, label %bb4780, label %bb2432

bb2432:                                           ; preds = %bb2425
  %i2433 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2434 = load i32, ptr %i2433, align 8
  %i2435 = shl i32 %i2434, 8
  %i2436 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2437 = load ptr, ptr %i2436, align 8
  %i2438 = getelementptr inbounds %struct.bz_stream, ptr %i2437, i32 0, i32 0
  %i2439 = load ptr, ptr %i2438, align 8
  %i2440 = load i8, ptr %i2439, align 1
  %i2441 = zext i8 %i2440 to i32
  %i2442 = or i32 %i2435, %i2441
  %i2443 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i2442, ptr %i2443, align 8
  %i2444 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2445 = load i32, ptr %i2444, align 4
  %i2446 = add nsw i32 %i2445, 8
  store i32 %i2446, ptr %i2444, align 4
  %i2447 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2448 = load ptr, ptr %i2447, align 8
  %i2449 = getelementptr inbounds %struct.bz_stream, ptr %i2448, i32 0, i32 0
  %i2450 = load ptr, ptr %i2449, align 8
  %i2451 = getelementptr inbounds i8, ptr %i2450, i32 1
  store ptr %i2451, ptr %i2449, align 8
  %i2452 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2453 = load ptr, ptr %i2452, align 8
  %i2454 = getelementptr inbounds %struct.bz_stream, ptr %i2453, i32 0, i32 1
  %i2455 = load i32, ptr %i2454, align 8
  %i2456 = add i32 %i2455, -1
  store i32 %i2456, ptr %i2454, align 8
  %i2457 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2458 = load ptr, ptr %i2457, align 8
  %i2459 = getelementptr inbounds %struct.bz_stream, ptr %i2458, i32 0, i32 2
  %i2460 = load i32, ptr %i2459, align 4
  %i2461 = add i32 %i2460, 1
  store i32 %i2461, ptr %i2459, align 4
  %i2462 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2463 = load ptr, ptr %i2462, align 8
  %i2464 = getelementptr inbounds %struct.bz_stream, ptr %i2463, i32 0, i32 2
  %i2465 = load i32, ptr %i2464, align 4
  %i2466 = icmp eq i32 %i2465, 0
  br i1 %i2466, label %bb2467, label %bb2473

bb2467:                                           ; preds = %bb2432
  %i2468 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2469 = load ptr, ptr %i2468, align 8
  %i2470 = getelementptr inbounds %struct.bz_stream, ptr %i2469, i32 0, i32 3
  %i2471 = load i32, ptr %i2470, align 8
  %i2472 = add i32 %i2471, 1
  store i32 %i2472, ptr %i2470, align 8
  br label %bb2473

bb2473:                                           ; preds = %bb2467, %bb2432
  br label %bb2409

bb2479:                                           ; preds = %bb2413, %bb399
  %.5234 = phi i32 [ %i429, %bb399 ], [ %.4233, %bb2413 ]
  %.9115 = phi i32 [ %i411, %bb399 ], [ %.8114, %bb2413 ]
  %.993 = phi i32 [ %i409, %bb399 ], [ %.892, %bb2413 ]
  %.1071 = phi i32 [ %i407, %bb399 ], [ %.970, %bb2413 ]
  %.547 = phi i32 [ %i405, %bb399 ], [ %.446, %bb2413 ]
  %.1427 = phi i32 [ %i403, %bb399 ], [ %.1326, %bb2413 ]
  %.18 = phi i32 [ %i401, %bb399 ], [ %.1712, %bb2413 ]
  %i2480 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 35, ptr %i2480, align 8
  br label %bb2481

bb2481:                                           ; preds = %bb2545, %bb2479
  %i2482 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2483 = load i32, ptr %i2482, align 4
  %i2484 = icmp sge i32 %i2483, 1
  br i1 %i2484, label %bb2485, label %bb2497

bb2485:                                           ; preds = %bb2481
  %i2486 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2487 = load i32, ptr %i2486, align 8
  %i2488 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2489 = load i32, ptr %i2488, align 4
  %i2490 = sub nsw i32 %i2489, 1
  %i2491 = lshr i32 %i2487, %i2490
  %i2492 = and i32 %i2491, 1
  %i2493 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2494 = load i32, ptr %i2493, align 4
  %i2495 = sub nsw i32 %i2494, 1
  store i32 %i2495, ptr %i2493, align 4
  %i2496 = trunc i32 %i2492 to i8
  %i2547 = zext i8 %i2496 to i32
  %i2548 = icmp eq i32 %i2547, 0
  %i2550 = add nsw i32 %.5234, 1
  %i2552 = add nsw i32 %.5234, -1
  %.6235 = select i1 %i2548, i32 %i2550, i32 %i2552
  br label %bb2401

bb2497:                                           ; preds = %bb2481
  %i2498 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2499 = load ptr, ptr %i2498, align 8
  %i2500 = getelementptr inbounds %struct.bz_stream, ptr %i2499, i32 0, i32 1
  %i2501 = load i32, ptr %i2500, align 8
  %i2502 = icmp eq i32 %i2501, 0
  br i1 %i2502, label %bb4780, label %bb2504

bb2504:                                           ; preds = %bb2497
  %i2505 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2506 = load i32, ptr %i2505, align 8
  %i2507 = shl i32 %i2506, 8
  %i2508 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2509 = load ptr, ptr %i2508, align 8
  %i2510 = getelementptr inbounds %struct.bz_stream, ptr %i2509, i32 0, i32 0
  %i2511 = load ptr, ptr %i2510, align 8
  %i2512 = load i8, ptr %i2511, align 1
  %i2513 = zext i8 %i2512 to i32
  %i2514 = or i32 %i2507, %i2513
  %i2515 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i2514, ptr %i2515, align 8
  %i2516 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2517 = load i32, ptr %i2516, align 4
  %i2518 = add nsw i32 %i2517, 8
  store i32 %i2518, ptr %i2516, align 4
  %i2519 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2520 = load ptr, ptr %i2519, align 8
  %i2521 = getelementptr inbounds %struct.bz_stream, ptr %i2520, i32 0, i32 0
  %i2522 = load ptr, ptr %i2521, align 8
  %i2523 = getelementptr inbounds i8, ptr %i2522, i32 1
  store ptr %i2523, ptr %i2521, align 8
  %i2524 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2525 = load ptr, ptr %i2524, align 8
  %i2526 = getelementptr inbounds %struct.bz_stream, ptr %i2525, i32 0, i32 1
  %i2527 = load i32, ptr %i2526, align 8
  %i2528 = add i32 %i2527, -1
  store i32 %i2528, ptr %i2526, align 8
  %i2529 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2530 = load ptr, ptr %i2529, align 8
  %i2531 = getelementptr inbounds %struct.bz_stream, ptr %i2530, i32 0, i32 2
  %i2532 = load i32, ptr %i2531, align 4
  %i2533 = add i32 %i2532, 1
  store i32 %i2533, ptr %i2531, align 4
  %i2534 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2535 = load ptr, ptr %i2534, align 8
  %i2536 = getelementptr inbounds %struct.bz_stream, ptr %i2535, i32 0, i32 2
  %i2537 = load i32, ptr %i2536, align 4
  %i2538 = icmp eq i32 %i2537, 0
  br i1 %i2538, label %bb2539, label %bb2545

bb2539:                                           ; preds = %bb2504
  %i2540 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2541 = load ptr, ptr %i2540, align 8
  %i2542 = getelementptr inbounds %struct.bz_stream, ptr %i2541, i32 0, i32 3
  %i2543 = load i32, ptr %i2542, align 8
  %i2544 = add i32 %i2543, 1
  store i32 %i2544, ptr %i2542, align 8
  br label %bb2545

bb2545:                                           ; preds = %bb2539, %bb2504
  br label %bb2481

bb2554:                                           ; preds = %bb2413
  %i2555 = trunc i32 %.4233 to i8
  %i2556 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 35
  %i2557 = sext i32 %.446 to i64
  %i2558 = getelementptr inbounds [6 x [258 x i8]], ptr %i2556, i64 0, i64 %i2557
  %i2559 = sext i32 %.1712 to i64
  %i2560 = getelementptr inbounds [258 x i8], ptr %i2558, i64 0, i64 %i2559
  store i8 %i2555, ptr %i2560, align 1
  %i2562 = add nsw i32 %.1712, 1
  br label %bb2398, !llvm.loop !15

bb2564:                                           ; preds = %bb2398
  %i2565 = add nsw i32 %.244, 1
  br label %bb2328, !llvm.loop !16

bb2567:                                           ; preds = %bb2328, %bb2609
  %.648 = phi i32 [ %i2630, %bb2609 ], [ 0, %bb2328 ]
  %i2568 = icmp slt i32 %.648, %.488
  br i1 %i2568, label %bb2570, label %bb2631

bb2570:                                           ; preds = %bb2567, %bb2607
  %.19 = phi i32 [ %i2608, %bb2607 ], [ 0, %bb2567 ]
  %.06 = phi i32 [ %.17, %bb2607 ], [ 0, %bb2567 ]
  %.04 = phi i32 [ %.15, %bb2607 ], [ 32, %bb2567 ]
  %i2571 = icmp slt i32 %.19, %.566
  br i1 %i2571, label %bb2572, label %bb2609

bb2572:                                           ; preds = %bb2570
  %i2573 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 35
  %i2574 = sext i32 %.648 to i64
  %i2575 = getelementptr inbounds [6 x [258 x i8]], ptr %i2573, i64 0, i64 %i2574
  %i2576 = sext i32 %.19 to i64
  %i2577 = getelementptr inbounds [258 x i8], ptr %i2575, i64 0, i64 %i2576
  %i2578 = load i8, ptr %i2577, align 1
  %i2579 = zext i8 %i2578 to i32
  %i2580 = icmp sgt i32 %i2579, %.06
  br i1 %i2580, label %bb2581, label %bb2589

bb2581:                                           ; preds = %bb2572
  %i2582 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 35
  %i2583 = sext i32 %.648 to i64
  %i2584 = getelementptr inbounds [6 x [258 x i8]], ptr %i2582, i64 0, i64 %i2583
  %i2585 = sext i32 %.19 to i64
  %i2586 = getelementptr inbounds [258 x i8], ptr %i2584, i64 0, i64 %i2585
  %i2587 = load i8, ptr %i2586, align 1
  %i2588 = zext i8 %i2587 to i32
  br label %bb2589

bb2589:                                           ; preds = %bb2581, %bb2572
  %.17 = phi i32 [ %i2588, %bb2581 ], [ %.06, %bb2572 ]
  %i2590 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 35
  %i2591 = sext i32 %.648 to i64
  %i2592 = getelementptr inbounds [6 x [258 x i8]], ptr %i2590, i64 0, i64 %i2591
  %i2593 = sext i32 %.19 to i64
  %i2594 = getelementptr inbounds [258 x i8], ptr %i2592, i64 0, i64 %i2593
  %i2595 = load i8, ptr %i2594, align 1
  %i2596 = zext i8 %i2595 to i32
  %i2597 = icmp slt i32 %i2596, %.04
  br i1 %i2597, label %bb2598, label %bb2607

bb2598:                                           ; preds = %bb2589
  %i2599 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 35
  %i2600 = sext i32 %.648 to i64
  %i2601 = getelementptr inbounds [6 x [258 x i8]], ptr %i2599, i64 0, i64 %i2600
  %i2602 = sext i32 %.19 to i64
  %i2603 = getelementptr inbounds [258 x i8], ptr %i2601, i64 0, i64 %i2602
  %i2604 = load i8, ptr %i2603, align 1
  %i2605 = zext i8 %i2604 to i32
  br label %bb2607

bb2607:                                           ; preds = %bb2589, %bb2598
  %.15 = phi i32 [ %i2605, %bb2598 ], [ %.04, %bb2589 ]
  %i2608 = add nsw i32 %.19, 1
  br label %bb2570, !llvm.loop !17

bb2609:                                           ; preds = %bb2570
  %i2610 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 36
  %i2611 = sext i32 %.648 to i64
  %i2612 = getelementptr inbounds [6 x [258 x i32]], ptr %i2610, i64 0, i64 %i2611
  %i2613 = getelementptr inbounds [258 x i32], ptr %i2612, i64 0, i64 0
  %i2614 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 37
  %i2615 = sext i32 %.648 to i64
  %i2616 = getelementptr inbounds [6 x [258 x i32]], ptr %i2614, i64 0, i64 %i2615
  %i2617 = getelementptr inbounds [258 x i32], ptr %i2616, i64 0, i64 0
  %i2618 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 38
  %i2619 = sext i32 %.648 to i64
  %i2620 = getelementptr inbounds [6 x [258 x i32]], ptr %i2618, i64 0, i64 %i2619
  %i2621 = getelementptr inbounds [258 x i32], ptr %i2620, i64 0, i64 0
  %i2622 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 35
  %i2623 = sext i32 %.648 to i64
  %i2624 = getelementptr inbounds [6 x [258 x i8]], ptr %i2622, i64 0, i64 %i2623
  %i2625 = getelementptr inbounds [258 x i8], ptr %i2624, i64 0, i64 0
  call void @BZ2_hbCreateDecodeTables(ptr noundef %i2613, ptr noundef %i2617, ptr noundef %i2621, ptr noundef %i2625, i32 noundef %.04, i32 noundef %.06, i32 noundef %.566)
  %i2626 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 39
  %i2627 = sext i32 %.648 to i64
  %i2628 = getelementptr inbounds [6 x i32], ptr %i2626, i64 0, i64 %i2627
  store i32 %.04, ptr %i2628, align 4
  %i2630 = add nsw i32 %.648, 1
  br label %bb2567, !llvm.loop !18

bb2631:                                           ; preds = %bb2567
  %i2632 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 27
  %i2633 = load i32, ptr %i2632, align 8
  %i2634 = add nsw i32 %i2633, 1
  %i2635 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i2636 = load i32, ptr %i2635, align 8
  %i2637 = mul nsw i32 100000, %i2636
  br label %bb2638

bb2638:                                           ; preds = %bb2640, %bb2631
  %.20 = phi i32 [ 0, %bb2631 ], [ %i2645, %bb2640 ]
  %i2639 = icmp sle i32 %.20, 255
  br i1 %i2639, label %bb2640, label %bb2647

bb2640:                                           ; preds = %bb2638
  %i2641 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 16
  %i2642 = sext i32 %.20 to i64
  %i2643 = getelementptr inbounds [256 x i32], ptr %i2641, i64 0, i64 %i2642
  store i32 0, ptr %i2643, align 4
  %i2645 = add nsw i32 %.20, 1
  br label %bb2638, !llvm.loop !19

bb2647:                                           ; preds = %bb2638, %bb2662
  %.0366 = phi i32 [ %i2668, %bb2662 ], [ 15, %bb2638 ]
  %.0363 = phi i32 [ %.1364, %bb2662 ], [ 4095, %bb2638 ]
  %i2648 = icmp sge i32 %.0366, 0
  br i1 %i2648, label %bb2650, label %bb2669

bb2650:                                           ; preds = %bb2647, %bb2652
  %.0365 = phi i32 [ %i2661, %bb2652 ], [ 15, %bb2647 ]
  %.1364 = phi i32 [ %i2659, %bb2652 ], [ %.0363, %bb2647 ]
  %i2651 = icmp sge i32 %.0365, 0
  br i1 %i2651, label %bb2652, label %bb2662

bb2652:                                           ; preds = %bb2650
  %i2653 = mul nsw i32 %.0366, 16
  %i2654 = add nsw i32 %i2653, %.0365
  %i2655 = trunc i32 %i2654 to i8
  %i2656 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i2657 = sext i32 %.1364 to i64
  %i2658 = getelementptr inbounds [4096 x i8], ptr %i2656, i64 0, i64 %i2657
  store i8 %i2655, ptr %i2658, align 1
  %i2659 = add nsw i32 %.1364, -1
  %i2661 = add nsw i32 %.0365, -1
  br label %bb2650, !llvm.loop !20

bb2662:                                           ; preds = %bb2650
  %i2663 = add nsw i32 %.1364, 1
  %i2664 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 32
  %i2665 = sext i32 %.0366 to i64
  %i2666 = getelementptr inbounds [16 x i32], ptr %i2664, i64 0, i64 %i2665
  store i32 %i2663, ptr %i2666, align 4
  %i2668 = add nsw i32 %.0366, -1
  br label %bb2647, !llvm.loop !21

bb2669:                                           ; preds = %bb2647
  %i2670 = icmp eq i32 0, 0
  br i1 %i2670, label %bb2671, label %bb2697

bb2671:                                           ; preds = %bb2669
  %i2672 = add nsw i32 -1, 1
  %i2673 = icmp sge i32 %i2672, %.4110
  br i1 %i2673, label %bb4780, label %bb2675

bb2675:                                           ; preds = %bb2671
  %i2676 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 33
  %i2677 = sext i32 %i2672 to i64
  %i2678 = getelementptr inbounds [18002 x i8], ptr %i2676, i64 0, i64 %i2677
  %i2679 = load i8, ptr %i2678, align 1
  %i2680 = zext i8 %i2679 to i32
  %i2681 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 39
  %i2682 = sext i32 %i2680 to i64
  %i2683 = getelementptr inbounds [6 x i32], ptr %i2681, i64 0, i64 %i2682
  %i2684 = load i32, ptr %i2683, align 4
  %i2685 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 36
  %i2686 = sext i32 %i2680 to i64
  %i2687 = getelementptr inbounds [6 x [258 x i32]], ptr %i2685, i64 0, i64 %i2686
  %i2688 = getelementptr inbounds [258 x i32], ptr %i2687, i64 0, i64 0
  %i2689 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 38
  %i2690 = sext i32 %i2680 to i64
  %i2691 = getelementptr inbounds [6 x [258 x i32]], ptr %i2689, i64 0, i64 %i2690
  %i2692 = getelementptr inbounds [258 x i32], ptr %i2691, i64 0, i64 0
  %i2693 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 37
  %i2694 = sext i32 %i2680 to i64
  %i2695 = getelementptr inbounds [6 x [258 x i32]], ptr %i2693, i64 0, i64 %i2694
  %i2696 = getelementptr inbounds [258 x i32], ptr %i2695, i64 0, i64 0
  br label %bb2697

bb2697:                                           ; preds = %bb2675, %bb2669
  %.0344 = phi ptr [ %i2692, %bb2675 ], [ %i447, %bb2669 ]
  %.0329 = phi ptr [ %i2696, %bb2675 ], [ %i445, %bb2669 ]
  %.0314 = phi ptr [ %i2688, %bb2675 ], [ %i443, %bb2669 ]
  %.0299 = phi i32 [ %i2684, %bb2675 ], [ %i441, %bb2669 ]
  %.0284 = phi i32 [ %i2680, %bb2675 ], [ %i439, %bb2669 ]
  %.0155 = phi i32 [ 50, %bb2675 ], [ 0, %bb2669 ]
  %.0140 = phi i32 [ %i2672, %bb2675 ], [ -1, %bb2669 ]
  %i2698 = add nsw i32 %.0155, -1
  br label %bb2699

bb2699:                                           ; preds = %bb2697, %bb399
  %.1345 = phi ptr [ %i447, %bb399 ], [ %.0344, %bb2697 ]
  %.1330 = phi ptr [ %i445, %bb399 ], [ %.0329, %bb2697 ]
  %.1315 = phi ptr [ %i443, %bb399 ], [ %.0314, %bb2697 ]
  %.1300 = phi i32 [ %i441, %bb399 ], [ %.0299, %bb2697 ]
  %.1285 = phi i32 [ %i439, %bb399 ], [ %.0284, %bb2697 ]
  %.0249 = phi i32 [ %i433, %bb399 ], [ %.0299, %bb2697 ]
  %.7236 = phi i32 [ %i429, %bb399 ], [ %.0229, %bb2697 ]
  %.0191 = phi i32 [ %i423, %bb399 ], [ 0, %bb2697 ]
  %.0179 = phi i32 [ %i421, %bb399 ], [ %i2637, %bb2697 ]
  %.1156 = phi i32 [ %i417, %bb399 ], [ %i2698, %bb2697 ]
  %.1141 = phi i32 [ %i415, %bb399 ], [ %.0140, %bb2697 ]
  %.0128 = phi i32 [ %i413, %bb399 ], [ %i2634, %bb2697 ]
  %.10116 = phi i32 [ %i411, %bb399 ], [ %.4110, %bb2697 ]
  %.1094 = phi i32 [ %i409, %bb399 ], [ %.488, %bb2697 ]
  %.1172 = phi i32 [ %i407, %bb399 ], [ %.566, %bb2697 ]
  %.749 = phi i32 [ %i405, %bb399 ], [ %.648, %bb2697 ]
  %.1528 = phi i32 [ %i403, %bb399 ], [ %.922, %bb2697 ]
  %.21 = phi i32 [ %i401, %bb399 ], [ %.20, %bb2697 ]
  %i2700 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 36, ptr %i2700, align 8
  br label %bb2701

bb2701:                                           ; preds = %bb2766, %bb2699
  %i2702 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2703 = load i32, ptr %i2702, align 4
  %i2704 = icmp sge i32 %i2703, %.0249
  br i1 %i2704, label %bb2705, label %bb2718

bb2705:                                           ; preds = %bb2701
  %i2706 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2707 = load i32, ptr %i2706, align 8
  %i2708 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2709 = load i32, ptr %i2708, align 4
  %i2710 = sub nsw i32 %i2709, %.0249
  %i2711 = lshr i32 %i2707, %i2710
  %i2712 = shl i32 1, %.0249
  %i2713 = sub nsw i32 %i2712, 1
  %i2714 = and i32 %i2711, %i2713
  %i2715 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2716 = load i32, ptr %i2715, align 4
  %i2717 = sub nsw i32 %i2716, %.0249
  store i32 %i2717, ptr %i2715, align 4
  br label %bb2768

bb2718:                                           ; preds = %bb2701
  %i2719 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2720 = load ptr, ptr %i2719, align 8
  %i2721 = getelementptr inbounds %struct.bz_stream, ptr %i2720, i32 0, i32 1
  %i2722 = load i32, ptr %i2721, align 8
  %i2723 = icmp eq i32 %i2722, 0
  br i1 %i2723, label %bb4780, label %bb2725

bb2725:                                           ; preds = %bb2718
  %i2726 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2727 = load i32, ptr %i2726, align 8
  %i2728 = shl i32 %i2727, 8
  %i2729 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2730 = load ptr, ptr %i2729, align 8
  %i2731 = getelementptr inbounds %struct.bz_stream, ptr %i2730, i32 0, i32 0
  %i2732 = load ptr, ptr %i2731, align 8
  %i2733 = load i8, ptr %i2732, align 1
  %i2734 = zext i8 %i2733 to i32
  %i2735 = or i32 %i2728, %i2734
  %i2736 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i2735, ptr %i2736, align 8
  %i2737 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2738 = load i32, ptr %i2737, align 4
  %i2739 = add nsw i32 %i2738, 8
  store i32 %i2739, ptr %i2737, align 4
  %i2740 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2741 = load ptr, ptr %i2740, align 8
  %i2742 = getelementptr inbounds %struct.bz_stream, ptr %i2741, i32 0, i32 0
  %i2743 = load ptr, ptr %i2742, align 8
  %i2744 = getelementptr inbounds i8, ptr %i2743, i32 1
  store ptr %i2744, ptr %i2742, align 8
  %i2745 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2746 = load ptr, ptr %i2745, align 8
  %i2747 = getelementptr inbounds %struct.bz_stream, ptr %i2746, i32 0, i32 1
  %i2748 = load i32, ptr %i2747, align 8
  %i2749 = add i32 %i2748, -1
  store i32 %i2749, ptr %i2747, align 8
  %i2750 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2751 = load ptr, ptr %i2750, align 8
  %i2752 = getelementptr inbounds %struct.bz_stream, ptr %i2751, i32 0, i32 2
  %i2753 = load i32, ptr %i2752, align 4
  %i2754 = add i32 %i2753, 1
  store i32 %i2754, ptr %i2752, align 4
  %i2755 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2756 = load ptr, ptr %i2755, align 8
  %i2757 = getelementptr inbounds %struct.bz_stream, ptr %i2756, i32 0, i32 2
  %i2758 = load i32, ptr %i2757, align 4
  %i2759 = icmp eq i32 %i2758, 0
  br i1 %i2759, label %bb2760, label %bb2766

bb2760:                                           ; preds = %bb2725
  %i2761 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2762 = load ptr, ptr %i2761, align 8
  %i2763 = getelementptr inbounds %struct.bz_stream, ptr %i2762, i32 0, i32 3
  %i2764 = load i32, ptr %i2763, align 8
  %i2765 = add i32 %i2764, 1
  store i32 %i2765, ptr %i2763, align 8
  br label %bb2766

bb2766:                                           ; preds = %bb2760, %bb2725
  br label %bb2701

bb2768:                                           ; preds = %bb2785, %bb2705
  %.2346 = phi ptr [ %.3347, %bb2785 ], [ %.1345, %bb2705 ]
  %.2331 = phi ptr [ %.3332, %bb2785 ], [ %.1330, %bb2705 ]
  %.2316 = phi ptr [ %.3317, %bb2785 ], [ %.1315, %bb2705 ]
  %.2301 = phi i32 [ %.3302, %bb2785 ], [ %.1300, %bb2705 ]
  %.2286 = phi i32 [ %.3287, %bb2785 ], [ %.1285, %bb2705 ]
  %.0272 = phi i32 [ %i2792, %bb2785 ], [ %i437, %bb2705 ]
  %.0261 = phi i32 [ %i2847, %bb2785 ], [ %i2714, %bb2705 ]
  %.1250 = phi i32 [ %.2251, %bb2785 ], [ %.0249, %bb2705 ]
  %.8237 = phi i32 [ %.9238, %bb2785 ], [ %.7236, %bb2705 ]
  %.1192 = phi i32 [ %.2193, %bb2785 ], [ %.0191, %bb2705 ]
  %.1180 = phi i32 [ %.2181, %bb2785 ], [ %.0179, %bb2705 ]
  %.2157 = phi i32 [ %.3158, %bb2785 ], [ %.1156, %bb2705 ]
  %.2142 = phi i32 [ %.3143, %bb2785 ], [ %.1141, %bb2705 ]
  %.1129 = phi i32 [ %.2130, %bb2785 ], [ %.0128, %bb2705 ]
  %.11117 = phi i32 [ %.12118, %bb2785 ], [ %.10116, %bb2705 ]
  %.1195 = phi i32 [ %.1296, %bb2785 ], [ %.1094, %bb2705 ]
  %.1273 = phi i32 [ %.1374, %bb2785 ], [ %.1172, %bb2705 ]
  %.850 = phi i32 [ %.951, %bb2785 ], [ %.749, %bb2705 ]
  %.1629 = phi i32 [ %.1730, %bb2785 ], [ %.1528, %bb2705 ]
  %.22 = phi i32 [ %.23, %bb2785 ], [ %.21, %bb2705 ]
  %i2769 = icmp sgt i32 %.1250, 20
  br i1 %i2769, label %bb4780, label %bb2771

bb2771:                                           ; preds = %bb2768
  %i2772 = sext i32 %.1250 to i64
  %i2773 = getelementptr inbounds i32, ptr %.2316, i64 %i2772
  %i2774 = load i32, ptr %i2773, align 4
  %i2775 = icmp sle i32 %.0261, %i2774
  br i1 %i2775, label %bb2848, label %bb2777

bb2777:                                           ; preds = %bb2771
  %i2778 = add nsw i32 %.1250, 1
  br label %bb2779

bb2779:                                           ; preds = %bb2777, %bb399
  %.3347 = phi ptr [ %i447, %bb399 ], [ %.2346, %bb2777 ]
  %.3332 = phi ptr [ %i445, %bb399 ], [ %.2331, %bb2777 ]
  %.3317 = phi ptr [ %i443, %bb399 ], [ %.2316, %bb2777 ]
  %.3302 = phi i32 [ %i441, %bb399 ], [ %.2301, %bb2777 ]
  %.3287 = phi i32 [ %i439, %bb399 ], [ %.2286, %bb2777 ]
  %.1274 = phi i32 [ %i437, %bb399 ], [ %.0272, %bb2777 ]
  %.1262 = phi i32 [ %i435, %bb399 ], [ %.0261, %bb2777 ]
  %.2251 = phi i32 [ %i433, %bb399 ], [ %i2778, %bb2777 ]
  %.9238 = phi i32 [ %i429, %bb399 ], [ %.8237, %bb2777 ]
  %.2193 = phi i32 [ %i423, %bb399 ], [ %.1192, %bb2777 ]
  %.2181 = phi i32 [ %i421, %bb399 ], [ %.1180, %bb2777 ]
  %.3158 = phi i32 [ %i417, %bb399 ], [ %.2157, %bb2777 ]
  %.3143 = phi i32 [ %i415, %bb399 ], [ %.2142, %bb2777 ]
  %.2130 = phi i32 [ %i413, %bb399 ], [ %.1129, %bb2777 ]
  %.12118 = phi i32 [ %i411, %bb399 ], [ %.11117, %bb2777 ]
  %.1296 = phi i32 [ %i409, %bb399 ], [ %.1195, %bb2777 ]
  %.1374 = phi i32 [ %i407, %bb399 ], [ %.1273, %bb2777 ]
  %.951 = phi i32 [ %i405, %bb399 ], [ %.850, %bb2777 ]
  %.1730 = phi i32 [ %i403, %bb399 ], [ %.1629, %bb2777 ]
  %.23 = phi i32 [ %i401, %bb399 ], [ %.22, %bb2777 ]
  %i2780 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 37, ptr %i2780, align 8
  br label %bb2781

bb2781:                                           ; preds = %bb2844, %bb2779
  %i2782 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2783 = load i32, ptr %i2782, align 4
  %i2784 = icmp sge i32 %i2783, 1
  br i1 %i2784, label %bb2785, label %bb2796

bb2785:                                           ; preds = %bb2781
  %i2786 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2787 = load i32, ptr %i2786, align 8
  %i2788 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2789 = load i32, ptr %i2788, align 4
  %i2790 = sub nsw i32 %i2789, 1
  %i2791 = lshr i32 %i2787, %i2790
  %i2792 = and i32 %i2791, 1
  %i2793 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2794 = load i32, ptr %i2793, align 4
  %i2795 = sub nsw i32 %i2794, 1
  store i32 %i2795, ptr %i2793, align 4
  %i2846 = shl i32 %.1262, 1
  %i2847 = or i32 %i2846, %i2792
  br label %bb2768

bb2796:                                           ; preds = %bb2781
  %i2797 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2798 = load ptr, ptr %i2797, align 8
  %i2799 = getelementptr inbounds %struct.bz_stream, ptr %i2798, i32 0, i32 1
  %i2800 = load i32, ptr %i2799, align 8
  %i2801 = icmp eq i32 %i2800, 0
  br i1 %i2801, label %bb4780, label %bb2803

bb2803:                                           ; preds = %bb2796
  %i2804 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2805 = load i32, ptr %i2804, align 8
  %i2806 = shl i32 %i2805, 8
  %i2807 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2808 = load ptr, ptr %i2807, align 8
  %i2809 = getelementptr inbounds %struct.bz_stream, ptr %i2808, i32 0, i32 0
  %i2810 = load ptr, ptr %i2809, align 8
  %i2811 = load i8, ptr %i2810, align 1
  %i2812 = zext i8 %i2811 to i32
  %i2813 = or i32 %i2806, %i2812
  %i2814 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i2813, ptr %i2814, align 8
  %i2815 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2816 = load i32, ptr %i2815, align 4
  %i2817 = add nsw i32 %i2816, 8
  store i32 %i2817, ptr %i2815, align 4
  %i2818 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2819 = load ptr, ptr %i2818, align 8
  %i2820 = getelementptr inbounds %struct.bz_stream, ptr %i2819, i32 0, i32 0
  %i2821 = load ptr, ptr %i2820, align 8
  %i2822 = getelementptr inbounds i8, ptr %i2821, i32 1
  store ptr %i2822, ptr %i2820, align 8
  %i2823 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2824 = load ptr, ptr %i2823, align 8
  %i2825 = getelementptr inbounds %struct.bz_stream, ptr %i2824, i32 0, i32 1
  %i2826 = load i32, ptr %i2825, align 8
  %i2827 = add i32 %i2826, -1
  store i32 %i2827, ptr %i2825, align 8
  %i2828 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2829 = load ptr, ptr %i2828, align 8
  %i2830 = getelementptr inbounds %struct.bz_stream, ptr %i2829, i32 0, i32 2
  %i2831 = load i32, ptr %i2830, align 4
  %i2832 = add i32 %i2831, 1
  store i32 %i2832, ptr %i2830, align 4
  %i2833 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2834 = load ptr, ptr %i2833, align 8
  %i2835 = getelementptr inbounds %struct.bz_stream, ptr %i2834, i32 0, i32 2
  %i2836 = load i32, ptr %i2835, align 4
  %i2837 = icmp eq i32 %i2836, 0
  br i1 %i2837, label %bb2838, label %bb2844

bb2838:                                           ; preds = %bb2803
  %i2839 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2840 = load ptr, ptr %i2839, align 8
  %i2841 = getelementptr inbounds %struct.bz_stream, ptr %i2840, i32 0, i32 3
  %i2842 = load i32, ptr %i2841, align 8
  %i2843 = add i32 %i2842, 1
  store i32 %i2843, ptr %i2841, align 8
  br label %bb2844

bb2844:                                           ; preds = %bb2838, %bb2803
  br label %bb2781

bb2848:                                           ; preds = %bb2771
  %i2849 = sext i32 %.1250 to i64
  %i2850 = getelementptr inbounds i32, ptr %.2331, i64 %i2849
  %i2851 = load i32, ptr %i2850, align 4
  %i2852 = sub nsw i32 %.0261, %i2851
  %i2853 = icmp slt i32 %i2852, 0
  br i1 %i2853, label %bb4780, label %bb2854

bb2854:                                           ; preds = %bb2848
  %i2855 = sext i32 %.1250 to i64
  %i2856 = getelementptr inbounds i32, ptr %.2331, i64 %i2855
  %i2857 = load i32, ptr %i2856, align 4
  %i2858 = sub nsw i32 %.0261, %i2857
  %i2859 = icmp sge i32 %i2858, 258
  br i1 %i2859, label %bb4780, label %bb2861

bb2861:                                           ; preds = %bb2854
  %i2862 = sext i32 %.1250 to i64
  %i2863 = getelementptr inbounds i32, ptr %.2331, i64 %i2862
  %i2864 = load i32, ptr %i2863, align 4
  %i2865 = sub nsw i32 %.0261, %i2864
  %i2866 = sext i32 %i2865 to i64
  %i2867 = getelementptr inbounds i32, ptr %.2346, i64 %i2866
  %i2868 = load i32, ptr %i2867, align 4
  br label %bb2869

bb2869:                                           ; preds = %bb3557, %bb3149, %bb2861
  %.4348 = phi ptr [ %.12356, %bb3557 ], [ %.8352, %bb3149 ], [ %.2346, %bb2861 ]
  %.4333 = phi ptr [ %.12341, %bb3557 ], [ %.8337, %bb3149 ], [ %.2331, %bb2861 ]
  %.4318 = phi ptr [ %.12326, %bb3557 ], [ %.8322, %bb3149 ], [ %.2316, %bb2861 ]
  %.4303 = phi i32 [ %.12311, %bb3557 ], [ %.8307, %bb3149 ], [ %.2301, %bb2861 ]
  %.4288 = phi i32 [ %.12296, %bb3557 ], [ %.8292, %bb3149 ], [ %.2286, %bb2861 ]
  %.2275 = phi i32 [ %.8281, %bb3557 ], [ %.5278, %bb3149 ], [ %.0272, %bb2861 ]
  %.2263 = phi i32 [ %.8269, %bb3557 ], [ %.5266, %bb3149 ], [ %.0261, %bb2861 ]
  %.3252 = phi i32 [ %.9258, %bb3557 ], [ %.6255, %bb3149 ], [ %.1250, %bb2861 ]
  %.10239 = phi i32 [ %.16245, %bb3557 ], [ %.13242, %bb3149 ], [ %.8237, %bb2861 ]
  %.0220 = phi i32 [ %.6226, %bb3557 ], [ %.3223, %bb3149 ], [ %i427, %bb2861 ]
  %.0206 = phi i32 [ %.11217, %bb3557 ], [ %.9215, %bb3149 ], [ %i425, %bb2861 ]
  %.3194 = phi i32 [ %.12203, %bb3557 ], [ %.10201, %bb3149 ], [ %.1192, %bb2861 ]
  %.3182 = phi i32 [ %.9188, %bb3557 ], [ %.6185, %bb3149 ], [ %.1180, %bb2861 ]
  %.0170 = phi i32 [ %i3564, %bb3557 ], [ %i3091, %bb3149 ], [ %i2868, %bb2861 ]
  %.4159 = phi i32 [ %.12167, %bb3557 ], [ %.8163, %bb3149 ], [ %.2157, %bb2861 ]
  %.4144 = phi i32 [ %.12152, %bb3557 ], [ %.8148, %bb3149 ], [ %.2142, %bb2861 ]
  %.3131 = phi i32 [ %.9137, %bb3557 ], [ %.6134, %bb3149 ], [ %.1129, %bb2861 ]
  %.13119 = phi i32 [ %.19125, %bb3557 ], [ %.16122, %bb3149 ], [ %.11117, %bb2861 ]
  %.1397 = phi i32 [ %.19103, %bb3557 ], [ %.16100, %bb3149 ], [ %.1195, %bb2861 ]
  %.1475 = phi i32 [ %.2081, %bb3557 ], [ %.1778, %bb3149 ], [ %.1273, %bb2861 ]
  %.1052 = phi i32 [ %.1658, %bb3557 ], [ %.1355, %bb3149 ], [ %.850, %bb2861 ]
  %.1831 = phi i32 [ %.2437, %bb3557 ], [ %.2134, %bb3149 ], [ %.1629, %bb2861 ]
  %.24 = phi i32 [ %.30, %bb3557 ], [ %.27, %bb3149 ], [ %.22, %bb2861 ]
  %i2870 = icmp eq i32 %.0170, %.3131
  br i1 %i2870, label %bb3565, label %bb2872

bb2872:                                           ; preds = %bb2869
  switch i32 %.0170, label %bb3150 [
    i32 0, label %bb2876
    i32 1, label %bb2876
  ]

bb2876:                                           ; preds = %bb2872, %bb2872
  br label %bb2877

bb2877:                                           ; preds = %bb3084, %bb3084, %bb2876
  %.5349 = phi ptr [ %.4348, %bb2876 ], [ %.8352, %bb3084 ], [ %.8352, %bb3084 ]
  %.5334 = phi ptr [ %.4333, %bb2876 ], [ %.8337, %bb3084 ], [ %.8337, %bb3084 ]
  %.5319 = phi ptr [ %.4318, %bb2876 ], [ %.8322, %bb3084 ], [ %.8322, %bb3084 ]
  %.5304 = phi i32 [ %.4303, %bb2876 ], [ %.8307, %bb3084 ], [ %.8307, %bb3084 ]
  %.5289 = phi i32 [ %.4288, %bb2876 ], [ %.8292, %bb3084 ], [ %.8292, %bb3084 ]
  %.3276 = phi i32 [ %.2275, %bb2876 ], [ %.5278, %bb3084 ], [ %.5278, %bb3084 ]
  %.3264 = phi i32 [ %.2263, %bb2876 ], [ %.5266, %bb3084 ], [ %.5266, %bb3084 ]
  %.4253 = phi i32 [ %.3252, %bb2876 ], [ %.6255, %bb3084 ], [ %.6255, %bb3084 ]
  %.11240 = phi i32 [ %.10239, %bb2876 ], [ %.13242, %bb3084 ], [ %.13242, %bb3084 ]
  %.1221 = phi i32 [ 1, %bb2876 ], [ %.3223, %bb3084 ], [ %.3223, %bb3084 ]
  %.1207 = phi i32 [ -1, %bb2876 ], [ %.5211, %bb3084 ], [ %.5211, %bb3084 ]
  %.4195 = phi i32 [ %.3194, %bb2876 ], [ %.6197, %bb3084 ], [ %.6197, %bb3084 ]
  %.4183 = phi i32 [ %.3182, %bb2876 ], [ %.6185, %bb3084 ], [ %.6185, %bb3084 ]
  %.1171 = phi i32 [ %.0170, %bb2876 ], [ %i3091, %bb3084 ], [ %i3091, %bb3084 ]
  %.5160 = phi i32 [ %.4159, %bb2876 ], [ %.8163, %bb3084 ], [ %.8163, %bb3084 ]
  %.5145 = phi i32 [ %.4144, %bb2876 ], [ %.8148, %bb3084 ], [ %.8148, %bb3084 ]
  %.4132 = phi i32 [ %.3131, %bb2876 ], [ %.6134, %bb3084 ], [ %.6134, %bb3084 ]
  %.14120 = phi i32 [ %.13119, %bb2876 ], [ %.16122, %bb3084 ], [ %.16122, %bb3084 ]
  %.1498 = phi i32 [ %.1397, %bb2876 ], [ %.16100, %bb3084 ], [ %.16100, %bb3084 ]
  %.1576 = phi i32 [ %.1475, %bb2876 ], [ %.1778, %bb3084 ], [ %.1778, %bb3084 ]
  %.1153 = phi i32 [ %.1052, %bb2876 ], [ %.1355, %bb3084 ], [ %.1355, %bb3084 ]
  %.1932 = phi i32 [ %.1831, %bb2876 ], [ %.2134, %bb3084 ], [ %.2134, %bb3084 ]
  %.25 = phi i32 [ %.24, %bb2876 ], [ %.27, %bb3084 ], [ %.27, %bb3084 ]
  %i2878 = icmp sge i32 %.1221, 2097152
  br i1 %i2878, label %bb4780, label %bb2880

bb2880:                                           ; preds = %bb2877
  switch i32 %.1171, label %bb2891 [
    i32 0, label %bb2882
    i32 1, label %bb2887
  ]

bb2882:                                           ; preds = %bb2880
  %i2883 = mul nsw i32 1, %.1221
  %i2884 = add nsw i32 %.1207, %i2883
  br label %bb2891

bb2887:                                           ; preds = %bb2880
  %i2888 = mul nsw i32 2, %.1221
  %i2889 = add nsw i32 %.1207, %i2888
  br label %bb2891

bb2891:                                           ; preds = %bb2887, %bb2880, %bb2882
  %.3209 = phi i32 [ %i2884, %bb2882 ], [ %i2889, %bb2887 ], [ %.1207, %bb2880 ]
  %i2892 = mul nsw i32 %.1221, 2
  %i2893 = icmp eq i32 %.5160, 0
  br i1 %i2893, label %bb2894, label %bb2920

bb2894:                                           ; preds = %bb2891
  %i2895 = add nsw i32 %.5145, 1
  %i2896 = icmp sge i32 %i2895, %.14120
  br i1 %i2896, label %bb4780, label %bb2898

bb2898:                                           ; preds = %bb2894
  %i2899 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 33
  %i2900 = sext i32 %i2895 to i64
  %i2901 = getelementptr inbounds [18002 x i8], ptr %i2899, i64 0, i64 %i2900
  %i2902 = load i8, ptr %i2901, align 1
  %i2903 = zext i8 %i2902 to i32
  %i2904 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 39
  %i2905 = sext i32 %i2903 to i64
  %i2906 = getelementptr inbounds [6 x i32], ptr %i2904, i64 0, i64 %i2905
  %i2907 = load i32, ptr %i2906, align 4
  %i2908 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 36
  %i2909 = sext i32 %i2903 to i64
  %i2910 = getelementptr inbounds [6 x [258 x i32]], ptr %i2908, i64 0, i64 %i2909
  %i2911 = getelementptr inbounds [258 x i32], ptr %i2910, i64 0, i64 0
  %i2912 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 38
  %i2913 = sext i32 %i2903 to i64
  %i2914 = getelementptr inbounds [6 x [258 x i32]], ptr %i2912, i64 0, i64 %i2913
  %i2915 = getelementptr inbounds [258 x i32], ptr %i2914, i64 0, i64 0
  %i2916 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 37
  %i2917 = sext i32 %i2903 to i64
  %i2918 = getelementptr inbounds [6 x [258 x i32]], ptr %i2916, i64 0, i64 %i2917
  %i2919 = getelementptr inbounds [258 x i32], ptr %i2918, i64 0, i64 0
  br label %bb2920

bb2920:                                           ; preds = %bb2898, %bb2891
  %.6350 = phi ptr [ %i2915, %bb2898 ], [ %.5349, %bb2891 ]
  %.6335 = phi ptr [ %i2919, %bb2898 ], [ %.5334, %bb2891 ]
  %.6320 = phi ptr [ %i2911, %bb2898 ], [ %.5319, %bb2891 ]
  %.6305 = phi i32 [ %i2907, %bb2898 ], [ %.5304, %bb2891 ]
  %.6290 = phi i32 [ %i2903, %bb2898 ], [ %.5289, %bb2891 ]
  %.6161 = phi i32 [ 50, %bb2898 ], [ %.5160, %bb2891 ]
  %.6146 = phi i32 [ %i2895, %bb2898 ], [ %.5145, %bb2891 ]
  %i2921 = add nsw i32 %.6161, -1
  br label %bb2922

bb2922:                                           ; preds = %bb2920, %bb399
  %.7351 = phi ptr [ %.6350, %bb2920 ], [ %i447, %bb399 ]
  %.7336 = phi ptr [ %.6335, %bb2920 ], [ %i445, %bb399 ]
  %.7321 = phi ptr [ %.6320, %bb2920 ], [ %i443, %bb399 ]
  %.7306 = phi i32 [ %.6305, %bb2920 ], [ %i441, %bb399 ]
  %.7291 = phi i32 [ %.6290, %bb2920 ], [ %i439, %bb399 ]
  %.4277 = phi i32 [ %.3276, %bb2920 ], [ %i437, %bb399 ]
  %.4265 = phi i32 [ %.3264, %bb2920 ], [ %i435, %bb399 ]
  %.5254 = phi i32 [ %.6305, %bb2920 ], [ %i433, %bb399 ]
  %.12241 = phi i32 [ %.11240, %bb2920 ], [ %i429, %bb399 ]
  %.2222 = phi i32 [ %i2892, %bb2920 ], [ %i427, %bb399 ]
  %.4210 = phi i32 [ %.3209, %bb2920 ], [ %i425, %bb399 ]
  %.5196 = phi i32 [ %.4195, %bb2920 ], [ %i423, %bb399 ]
  %.5184 = phi i32 [ %.4183, %bb2920 ], [ %i421, %bb399 ]
  %.2172 = phi i32 [ %.1171, %bb2920 ], [ %i419, %bb399 ]
  %.7162 = phi i32 [ %i2921, %bb2920 ], [ %i417, %bb399 ]
  %.7147 = phi i32 [ %.6146, %bb2920 ], [ %i415, %bb399 ]
  %.5133 = phi i32 [ %.4132, %bb2920 ], [ %i413, %bb399 ]
  %.15121 = phi i32 [ %.14120, %bb2920 ], [ %i411, %bb399 ]
  %.1599 = phi i32 [ %.1498, %bb2920 ], [ %i409, %bb399 ]
  %.1677 = phi i32 [ %.1576, %bb2920 ], [ %i407, %bb399 ]
  %.1254 = phi i32 [ %.1153, %bb2920 ], [ %i405, %bb399 ]
  %.2033 = phi i32 [ %.1932, %bb2920 ], [ %i403, %bb399 ]
  %.26 = phi i32 [ %.25, %bb2920 ], [ %i401, %bb399 ]
  %i2923 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 38, ptr %i2923, align 8
  br label %bb2924

bb2924:                                           ; preds = %bb2989, %bb2922
  %i2925 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2926 = load i32, ptr %i2925, align 4
  %i2927 = icmp sge i32 %i2926, %.5254
  br i1 %i2927, label %bb2928, label %bb2941

bb2928:                                           ; preds = %bb2924
  %i2929 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2930 = load i32, ptr %i2929, align 8
  %i2931 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2932 = load i32, ptr %i2931, align 4
  %i2933 = sub nsw i32 %i2932, %.5254
  %i2934 = lshr i32 %i2930, %i2933
  %i2935 = shl i32 1, %.5254
  %i2936 = sub nsw i32 %i2935, 1
  %i2937 = and i32 %i2934, %i2936
  %i2938 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2939 = load i32, ptr %i2938, align 4
  %i2940 = sub nsw i32 %i2939, %.5254
  store i32 %i2940, ptr %i2938, align 4
  br label %bb2991

bb2941:                                           ; preds = %bb2924
  %i2942 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2943 = load ptr, ptr %i2942, align 8
  %i2944 = getelementptr inbounds %struct.bz_stream, ptr %i2943, i32 0, i32 1
  %i2945 = load i32, ptr %i2944, align 8
  %i2946 = icmp eq i32 %i2945, 0
  br i1 %i2946, label %bb4780, label %bb2948

bb2948:                                           ; preds = %bb2941
  %i2949 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i2950 = load i32, ptr %i2949, align 8
  %i2951 = shl i32 %i2950, 8
  %i2952 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2953 = load ptr, ptr %i2952, align 8
  %i2954 = getelementptr inbounds %struct.bz_stream, ptr %i2953, i32 0, i32 0
  %i2955 = load ptr, ptr %i2954, align 8
  %i2956 = load i8, ptr %i2955, align 1
  %i2957 = zext i8 %i2956 to i32
  %i2958 = or i32 %i2951, %i2957
  %i2959 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i2958, ptr %i2959, align 8
  %i2960 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i2961 = load i32, ptr %i2960, align 4
  %i2962 = add nsw i32 %i2961, 8
  store i32 %i2962, ptr %i2960, align 4
  %i2963 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2964 = load ptr, ptr %i2963, align 8
  %i2965 = getelementptr inbounds %struct.bz_stream, ptr %i2964, i32 0, i32 0
  %i2966 = load ptr, ptr %i2965, align 8
  %i2967 = getelementptr inbounds i8, ptr %i2966, i32 1
  store ptr %i2967, ptr %i2965, align 8
  %i2968 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2969 = load ptr, ptr %i2968, align 8
  %i2970 = getelementptr inbounds %struct.bz_stream, ptr %i2969, i32 0, i32 1
  %i2971 = load i32, ptr %i2970, align 8
  %i2972 = add i32 %i2971, -1
  store i32 %i2972, ptr %i2970, align 8
  %i2973 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2974 = load ptr, ptr %i2973, align 8
  %i2975 = getelementptr inbounds %struct.bz_stream, ptr %i2974, i32 0, i32 2
  %i2976 = load i32, ptr %i2975, align 4
  %i2977 = add i32 %i2976, 1
  store i32 %i2977, ptr %i2975, align 4
  %i2978 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2979 = load ptr, ptr %i2978, align 8
  %i2980 = getelementptr inbounds %struct.bz_stream, ptr %i2979, i32 0, i32 2
  %i2981 = load i32, ptr %i2980, align 4
  %i2982 = icmp eq i32 %i2981, 0
  br i1 %i2982, label %bb2983, label %bb2989

bb2983:                                           ; preds = %bb2948
  %i2984 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i2985 = load ptr, ptr %i2984, align 8
  %i2986 = getelementptr inbounds %struct.bz_stream, ptr %i2985, i32 0, i32 3
  %i2987 = load i32, ptr %i2986, align 8
  %i2988 = add i32 %i2987, 1
  store i32 %i2988, ptr %i2986, align 8
  br label %bb2989

bb2989:                                           ; preds = %bb2983, %bb2948
  br label %bb2924

bb2991:                                           ; preds = %bb3008, %bb2928
  %.8352 = phi ptr [ %.7351, %bb2928 ], [ %.9353, %bb3008 ]
  %.8337 = phi ptr [ %.7336, %bb2928 ], [ %.9338, %bb3008 ]
  %.8322 = phi ptr [ %.7321, %bb2928 ], [ %.9323, %bb3008 ]
  %.8307 = phi i32 [ %.7306, %bb2928 ], [ %.9308, %bb3008 ]
  %.8292 = phi i32 [ %.7291, %bb2928 ], [ %.9293, %bb3008 ]
  %.5278 = phi i32 [ %.4277, %bb2928 ], [ %i3015, %bb3008 ]
  %.5266 = phi i32 [ %i2937, %bb2928 ], [ %i3070, %bb3008 ]
  %.6255 = phi i32 [ %.5254, %bb2928 ], [ %.7256, %bb3008 ]
  %.13242 = phi i32 [ %.12241, %bb2928 ], [ %.14243, %bb3008 ]
  %.3223 = phi i32 [ %.2222, %bb2928 ], [ %.4224, %bb3008 ]
  %.5211 = phi i32 [ %.4210, %bb2928 ], [ %.6212, %bb3008 ]
  %.6197 = phi i32 [ %.5196, %bb2928 ], [ %.7198, %bb3008 ]
  %.6185 = phi i32 [ %.5184, %bb2928 ], [ %.7186, %bb3008 ]
  %.3173 = phi i32 [ %.2172, %bb2928 ], [ %.4174, %bb3008 ]
  %.8163 = phi i32 [ %.7162, %bb2928 ], [ %.9164, %bb3008 ]
  %.8148 = phi i32 [ %.7147, %bb2928 ], [ %.9149, %bb3008 ]
  %.6134 = phi i32 [ %.5133, %bb2928 ], [ %.7135, %bb3008 ]
  %.16122 = phi i32 [ %.15121, %bb2928 ], [ %.17123, %bb3008 ]
  %.16100 = phi i32 [ %.1599, %bb2928 ], [ %.17101, %bb3008 ]
  %.1778 = phi i32 [ %.1677, %bb2928 ], [ %.1879, %bb3008 ]
  %.1355 = phi i32 [ %.1254, %bb2928 ], [ %.1456, %bb3008 ]
  %.2134 = phi i32 [ %.2033, %bb2928 ], [ %.2235, %bb3008 ]
  %.27 = phi i32 [ %.26, %bb2928 ], [ %.28, %bb3008 ]
  %i2992 = icmp sgt i32 %.6255, 20
  br i1 %i2992, label %bb4780, label %bb2994

bb2994:                                           ; preds = %bb2991
  %i2995 = sext i32 %.6255 to i64
  %i2996 = getelementptr inbounds i32, ptr %.8322, i64 %i2995
  %i2997 = load i32, ptr %i2996, align 4
  %i2998 = icmp sle i32 %.5266, %i2997
  br i1 %i2998, label %bb3071, label %bb3000

bb3000:                                           ; preds = %bb2994
  %i3001 = add nsw i32 %.6255, 1
  br label %bb3002

bb3002:                                           ; preds = %bb3000, %bb399
  %.9353 = phi ptr [ %.8352, %bb3000 ], [ %i447, %bb399 ]
  %.9338 = phi ptr [ %.8337, %bb3000 ], [ %i445, %bb399 ]
  %.9323 = phi ptr [ %.8322, %bb3000 ], [ %i443, %bb399 ]
  %.9308 = phi i32 [ %.8307, %bb3000 ], [ %i441, %bb399 ]
  %.9293 = phi i32 [ %.8292, %bb3000 ], [ %i439, %bb399 ]
  %.6279 = phi i32 [ %.5278, %bb3000 ], [ %i437, %bb399 ]
  %.6267 = phi i32 [ %.5266, %bb3000 ], [ %i435, %bb399 ]
  %.7256 = phi i32 [ %i3001, %bb3000 ], [ %i433, %bb399 ]
  %.14243 = phi i32 [ %.13242, %bb3000 ], [ %i429, %bb399 ]
  %.4224 = phi i32 [ %.3223, %bb3000 ], [ %i427, %bb399 ]
  %.6212 = phi i32 [ %.5211, %bb3000 ], [ %i425, %bb399 ]
  %.7198 = phi i32 [ %.6197, %bb3000 ], [ %i423, %bb399 ]
  %.7186 = phi i32 [ %.6185, %bb3000 ], [ %i421, %bb399 ]
  %.4174 = phi i32 [ %.3173, %bb3000 ], [ %i419, %bb399 ]
  %.9164 = phi i32 [ %.8163, %bb3000 ], [ %i417, %bb399 ]
  %.9149 = phi i32 [ %.8148, %bb3000 ], [ %i415, %bb399 ]
  %.7135 = phi i32 [ %.6134, %bb3000 ], [ %i413, %bb399 ]
  %.17123 = phi i32 [ %.16122, %bb3000 ], [ %i411, %bb399 ]
  %.17101 = phi i32 [ %.16100, %bb3000 ], [ %i409, %bb399 ]
  %.1879 = phi i32 [ %.1778, %bb3000 ], [ %i407, %bb399 ]
  %.1456 = phi i32 [ %.1355, %bb3000 ], [ %i405, %bb399 ]
  %.2235 = phi i32 [ %.2134, %bb3000 ], [ %i403, %bb399 ]
  %.28 = phi i32 [ %.27, %bb3000 ], [ %i401, %bb399 ]
  %i3003 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 39, ptr %i3003, align 8
  br label %bb3004

bb3004:                                           ; preds = %bb3067, %bb3002
  %i3005 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i3006 = load i32, ptr %i3005, align 4
  %i3007 = icmp sge i32 %i3006, 1
  br i1 %i3007, label %bb3008, label %bb3019

bb3008:                                           ; preds = %bb3004
  %i3009 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i3010 = load i32, ptr %i3009, align 8
  %i3011 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i3012 = load i32, ptr %i3011, align 4
  %i3013 = sub nsw i32 %i3012, 1
  %i3014 = lshr i32 %i3010, %i3013
  %i3015 = and i32 %i3014, 1
  %i3016 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i3017 = load i32, ptr %i3016, align 4
  %i3018 = sub nsw i32 %i3017, 1
  store i32 %i3018, ptr %i3016, align 4
  %i3069 = shl i32 %.6267, 1
  %i3070 = or i32 %i3069, %i3015
  br label %bb2991

bb3019:                                           ; preds = %bb3004
  %i3020 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3021 = load ptr, ptr %i3020, align 8
  %i3022 = getelementptr inbounds %struct.bz_stream, ptr %i3021, i32 0, i32 1
  %i3023 = load i32, ptr %i3022, align 8
  %i3024 = icmp eq i32 %i3023, 0
  br i1 %i3024, label %bb4780, label %bb3026

bb3026:                                           ; preds = %bb3019
  %i3027 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i3028 = load i32, ptr %i3027, align 8
  %i3029 = shl i32 %i3028, 8
  %i3030 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3031 = load ptr, ptr %i3030, align 8
  %i3032 = getelementptr inbounds %struct.bz_stream, ptr %i3031, i32 0, i32 0
  %i3033 = load ptr, ptr %i3032, align 8
  %i3034 = load i8, ptr %i3033, align 1
  %i3035 = zext i8 %i3034 to i32
  %i3036 = or i32 %i3029, %i3035
  %i3037 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i3036, ptr %i3037, align 8
  %i3038 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i3039 = load i32, ptr %i3038, align 4
  %i3040 = add nsw i32 %i3039, 8
  store i32 %i3040, ptr %i3038, align 4
  %i3041 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3042 = load ptr, ptr %i3041, align 8
  %i3043 = getelementptr inbounds %struct.bz_stream, ptr %i3042, i32 0, i32 0
  %i3044 = load ptr, ptr %i3043, align 8
  %i3045 = getelementptr inbounds i8, ptr %i3044, i32 1
  store ptr %i3045, ptr %i3043, align 8
  %i3046 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3047 = load ptr, ptr %i3046, align 8
  %i3048 = getelementptr inbounds %struct.bz_stream, ptr %i3047, i32 0, i32 1
  %i3049 = load i32, ptr %i3048, align 8
  %i3050 = add i32 %i3049, -1
  store i32 %i3050, ptr %i3048, align 8
  %i3051 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3052 = load ptr, ptr %i3051, align 8
  %i3053 = getelementptr inbounds %struct.bz_stream, ptr %i3052, i32 0, i32 2
  %i3054 = load i32, ptr %i3053, align 4
  %i3055 = add i32 %i3054, 1
  store i32 %i3055, ptr %i3053, align 4
  %i3056 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3057 = load ptr, ptr %i3056, align 8
  %i3058 = getelementptr inbounds %struct.bz_stream, ptr %i3057, i32 0, i32 2
  %i3059 = load i32, ptr %i3058, align 4
  %i3060 = icmp eq i32 %i3059, 0
  br i1 %i3060, label %bb3061, label %bb3067

bb3061:                                           ; preds = %bb3026
  %i3062 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3063 = load ptr, ptr %i3062, align 8
  %i3064 = getelementptr inbounds %struct.bz_stream, ptr %i3063, i32 0, i32 3
  %i3065 = load i32, ptr %i3064, align 8
  %i3066 = add i32 %i3065, 1
  store i32 %i3066, ptr %i3064, align 8
  br label %bb3067

bb3067:                                           ; preds = %bb3061, %bb3026
  br label %bb3004

bb3071:                                           ; preds = %bb2994
  %i3072 = sext i32 %.6255 to i64
  %i3073 = getelementptr inbounds i32, ptr %.8337, i64 %i3072
  %i3074 = load i32, ptr %i3073, align 4
  %i3075 = sub nsw i32 %.5266, %i3074
  %i3076 = icmp slt i32 %i3075, 0
  br i1 %i3076, label %bb4780, label %bb3077

bb3077:                                           ; preds = %bb3071
  %i3078 = sext i32 %.6255 to i64
  %i3079 = getelementptr inbounds i32, ptr %.8337, i64 %i3078
  %i3080 = load i32, ptr %i3079, align 4
  %i3081 = sub nsw i32 %.5266, %i3080
  %i3082 = icmp sge i32 %i3081, 258
  br i1 %i3082, label %bb4780, label %bb3084

bb3084:                                           ; preds = %bb3077
  %i3085 = sext i32 %.6255 to i64
  %i3086 = getelementptr inbounds i32, ptr %.8337, i64 %i3085
  %i3087 = load i32, ptr %i3086, align 4
  %i3088 = sub nsw i32 %.5266, %i3087
  %i3089 = sext i32 %i3088 to i64
  %i3090 = getelementptr inbounds i32, ptr %.8352, i64 %i3089
  %i3091 = load i32, ptr %i3090, align 4
  switch i32 %i3091, label %bb3098 [
    i32 1, label %bb2877
    i32 0, label %bb2877
  ]

bb3098:                                           ; preds = %bb3084
  %i3099 = add nsw i32 %.5211, 1
  %i3100 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 30
  %i3101 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3102 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 32
  %i3103 = getelementptr inbounds [16 x i32], ptr %i3102, i64 0, i64 0
  %i3104 = load i32, ptr %i3103, align 4
  %i3105 = sext i32 %i3104 to i64
  %i3106 = getelementptr inbounds [4096 x i8], ptr %i3101, i64 0, i64 %i3105
  %i3107 = load i8, ptr %i3106, align 1
  %i3108 = zext i8 %i3107 to i64
  %i3109 = getelementptr inbounds [256 x i8], ptr %i3100, i64 0, i64 %i3108
  %i3110 = load i8, ptr %i3109, align 1
  %i3111 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 16
  %i3112 = zext i8 %i3110 to i64
  %i3113 = getelementptr inbounds [256 x i32], ptr %i3111, i64 0, i64 %i3112
  %i3114 = load i32, ptr %i3113, align 4
  %i3115 = add nsw i32 %i3114, %i3099
  store i32 %i3115, ptr %i3113, align 4
  %i3116 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 10
  %i3117 = load i8, ptr %i3116, align 4
  %i3118 = icmp ne i8 %i3117, 0
  br i1 %i3118, label %bb3120, label %bb3135

bb3120:                                           ; preds = %bb3098, %bb3125
  %.7213 = phi i32 [ %i3132, %bb3125 ], [ %i3099, %bb3098 ]
  %.8199 = phi i32 [ %i3131, %bb3125 ], [ %.6197, %bb3098 ]
  %i3121 = icmp sgt i32 %.7213, 0
  br i1 %i3121, label %bb3122, label %bb3149

bb3122:                                           ; preds = %bb3120
  %i3123 = icmp sge i32 %.8199, %.6185
  br i1 %i3123, label %bb4780, label %bb3125

bb3125:                                           ; preds = %bb3122
  %i3126 = zext i8 %i3110 to i16
  %i3127 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i3128 = load ptr, ptr %i3127, align 8
  %i3129 = sext i32 %.8199 to i64
  %i3130 = getelementptr inbounds i16, ptr %i3128, i64 %i3129
  store i16 %i3126, ptr %i3130, align 2
  %i3131 = add nsw i32 %.8199, 1
  %i3132 = add nsw i32 %.7213, -1
  br label %bb3120, !llvm.loop !22

bb3135:                                           ; preds = %bb3098, %bb3140
  %.8214 = phi i32 [ %i3147, %bb3140 ], [ %i3099, %bb3098 ]
  %.9200 = phi i32 [ %i3146, %bb3140 ], [ %.6197, %bb3098 ]
  %i3136 = icmp sgt i32 %.8214, 0
  br i1 %i3136, label %bb3137, label %bb3149

bb3137:                                           ; preds = %bb3135
  %i3138 = icmp sge i32 %.9200, %.6185
  br i1 %i3138, label %bb4780, label %bb3140

bb3140:                                           ; preds = %bb3137
  %i3141 = zext i8 %i3110 to i32
  %i3142 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 20
  %i3143 = load ptr, ptr %i3142, align 8
  %i3144 = sext i32 %.9200 to i64
  %i3145 = getelementptr inbounds i32, ptr %i3143, i64 %i3144
  store i32 %i3141, ptr %i3145, align 4
  %i3146 = add nsw i32 %.9200, 1
  %i3147 = add nsw i32 %.8214, -1
  br label %bb3135, !llvm.loop !23

bb3149:                                           ; preds = %bb3135, %bb3120
  %.9215 = phi i32 [ %.7213, %bb3120 ], [ %.8214, %bb3135 ]
  %.10201 = phi i32 [ %.8199, %bb3120 ], [ %.9200, %bb3135 ]
  br label %bb2869

bb3150:                                           ; preds = %bb2872
  %i3151 = icmp sge i32 %.3194, %.3182
  br i1 %i3151, label %bb4780, label %bb3153

bb3153:                                           ; preds = %bb3150
  %i3154 = sub nsw i32 %.0170, 1
  %i3155 = icmp ult i32 %i3154, 16
  br i1 %i3155, label %bb3156, label %bb3224

bb3156:                                           ; preds = %bb3153
  %i3157 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 32
  %i3158 = getelementptr inbounds [16 x i32], ptr %i3157, i64 0, i64 0
  %i3159 = load i32, ptr %i3158, align 4
  %i3160 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3161 = add i32 %i3159, %i3154
  %i3162 = zext i32 %i3161 to i64
  %i3163 = getelementptr inbounds [4096 x i8], ptr %i3160, i64 0, i64 %i3162
  %i3164 = load i8, ptr %i3163, align 1
  br label %bb3165

bb3165:                                           ; preds = %bb3167, %bb3156
  %.01 = phi i32 [ %i3154, %bb3156 ], [ %i3204, %bb3167 ]
  %i3166 = icmp ugt i32 %.01, 3
  br i1 %i3166, label %bb3167, label %bb3206

bb3167:                                           ; preds = %bb3165
  %i3168 = add i32 %i3159, %.01
  %i3169 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3170 = sub nsw i32 %i3168, 1
  %i3171 = sext i32 %i3170 to i64
  %i3172 = getelementptr inbounds [4096 x i8], ptr %i3169, i64 0, i64 %i3171
  %i3173 = load i8, ptr %i3172, align 1
  %i3174 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3175 = sext i32 %i3168 to i64
  %i3176 = getelementptr inbounds [4096 x i8], ptr %i3174, i64 0, i64 %i3175
  store i8 %i3173, ptr %i3176, align 1
  %i3177 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3178 = sub nsw i32 %i3168, 2
  %i3179 = sext i32 %i3178 to i64
  %i3180 = getelementptr inbounds [4096 x i8], ptr %i3177, i64 0, i64 %i3179
  %i3181 = load i8, ptr %i3180, align 1
  %i3182 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3183 = sub nsw i32 %i3168, 1
  %i3184 = sext i32 %i3183 to i64
  %i3185 = getelementptr inbounds [4096 x i8], ptr %i3182, i64 0, i64 %i3184
  store i8 %i3181, ptr %i3185, align 1
  %i3186 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3187 = sub nsw i32 %i3168, 3
  %i3188 = sext i32 %i3187 to i64
  %i3189 = getelementptr inbounds [4096 x i8], ptr %i3186, i64 0, i64 %i3188
  %i3190 = load i8, ptr %i3189, align 1
  %i3191 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3192 = sub nsw i32 %i3168, 2
  %i3193 = sext i32 %i3192 to i64
  %i3194 = getelementptr inbounds [4096 x i8], ptr %i3191, i64 0, i64 %i3193
  store i8 %i3190, ptr %i3194, align 1
  %i3195 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3196 = sub nsw i32 %i3168, 4
  %i3197 = sext i32 %i3196 to i64
  %i3198 = getelementptr inbounds [4096 x i8], ptr %i3195, i64 0, i64 %i3197
  %i3199 = load i8, ptr %i3198, align 1
  %i3200 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3201 = sub nsw i32 %i3168, 3
  %i3202 = sext i32 %i3201 to i64
  %i3203 = getelementptr inbounds [4096 x i8], ptr %i3200, i64 0, i64 %i3202
  store i8 %i3199, ptr %i3203, align 1
  %i3204 = sub i32 %.01, 4
  br label %bb3165, !llvm.loop !24

bb3206:                                           ; preds = %bb3165, %bb3208
  %.1 = phi i32 [ %i3219, %bb3208 ], [ %.01, %bb3165 ]
  %i3207 = icmp ugt i32 %.1, 0
  br i1 %i3207, label %bb3208, label %bb3220

bb3208:                                           ; preds = %bb3206
  %i3209 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3210 = add i32 %i3159, %.1
  %i3211 = sub i32 %i3210, 1
  %i3212 = zext i32 %i3211 to i64
  %i3213 = getelementptr inbounds [4096 x i8], ptr %i3209, i64 0, i64 %i3212
  %i3214 = load i8, ptr %i3213, align 1
  %i3215 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3216 = add i32 %i3159, %.1
  %i3217 = zext i32 %i3216 to i64
  %i3218 = getelementptr inbounds [4096 x i8], ptr %i3215, i64 0, i64 %i3217
  store i8 %i3214, ptr %i3218, align 1
  %i3219 = add i32 %.1, -1
  br label %bb3206, !llvm.loop !25

bb3220:                                           ; preds = %bb3206
  %i3221 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3222 = sext i32 %i3159 to i64
  %i3223 = getelementptr inbounds [4096 x i8], ptr %i3221, i64 0, i64 %i3222
  store i8 %i3164, ptr %i3223, align 1
  br label %bb3331

bb3224:                                           ; preds = %bb3153
  %i3225 = udiv i32 %i3154, 16
  %i3226 = urem i32 %i3154, 16
  %i3227 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 32
  %i3228 = sext i32 %i3225 to i64
  %i3229 = getelementptr inbounds [16 x i32], ptr %i3227, i64 0, i64 %i3228
  %i3230 = load i32, ptr %i3229, align 4
  %i3231 = add nsw i32 %i3230, %i3226
  %i3232 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3233 = sext i32 %i3231 to i64
  %i3234 = getelementptr inbounds [4096 x i8], ptr %i3232, i64 0, i64 %i3233
  %i3235 = load i8, ptr %i3234, align 1
  br label %bb3236

bb3236:                                           ; preds = %bb3242, %bb3224
  %.0248 = phi i32 [ %i3231, %bb3224 ], [ %i3251, %bb3242 ]
  %i3237 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 32
  %i3238 = sext i32 %i3225 to i64
  %i3239 = getelementptr inbounds [16 x i32], ptr %i3237, i64 0, i64 %i3238
  %i3240 = load i32, ptr %i3239, align 4
  %i3241 = icmp sgt i32 %.0248, %i3240
  br i1 %i3241, label %bb3242, label %bb3252

bb3242:                                           ; preds = %bb3236
  %i3243 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3244 = sub nsw i32 %.0248, 1
  %i3245 = sext i32 %i3244 to i64
  %i3246 = getelementptr inbounds [4096 x i8], ptr %i3243, i64 0, i64 %i3245
  %i3247 = load i8, ptr %i3246, align 1
  %i3248 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3249 = sext i32 %.0248 to i64
  %i3250 = getelementptr inbounds [4096 x i8], ptr %i3248, i64 0, i64 %i3249
  store i8 %i3247, ptr %i3250, align 1
  %i3251 = add nsw i32 %.0248, -1
  br label %bb3236, !llvm.loop !26

bb3252:                                           ; preds = %bb3236
  %i3253 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 32
  %i3254 = sext i32 %i3225 to i64
  %i3255 = getelementptr inbounds [16 x i32], ptr %i3253, i64 0, i64 %i3254
  %i3256 = load i32, ptr %i3255, align 4
  %i3257 = add nsw i32 %i3256, 1
  store i32 %i3257, ptr %i3255, align 4
  br label %bb3258

bb3258:                                           ; preds = %bb3260, %bb3252
  %.08 = phi i32 [ %i3225, %bb3252 ], [ %i3284, %bb3260 ]
  %i3259 = icmp sgt i32 %.08, 0
  br i1 %i3259, label %bb3260, label %bb3285

bb3260:                                           ; preds = %bb3258
  %i3261 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 32
  %i3262 = sext i32 %.08 to i64
  %i3263 = getelementptr inbounds [16 x i32], ptr %i3261, i64 0, i64 %i3262
  %i3264 = load i32, ptr %i3263, align 4
  %i3265 = add nsw i32 %i3264, -1
  store i32 %i3265, ptr %i3263, align 4
  %i3266 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3267 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 32
  %i3268 = sub nsw i32 %.08, 1
  %i3269 = sext i32 %i3268 to i64
  %i3270 = getelementptr inbounds [16 x i32], ptr %i3267, i64 0, i64 %i3269
  %i3271 = load i32, ptr %i3270, align 4
  %i3272 = add nsw i32 %i3271, 16
  %i3273 = sub nsw i32 %i3272, 1
  %i3274 = sext i32 %i3273 to i64
  %i3275 = getelementptr inbounds [4096 x i8], ptr %i3266, i64 0, i64 %i3274
  %i3276 = load i8, ptr %i3275, align 1
  %i3277 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3278 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 32
  %i3279 = sext i32 %.08 to i64
  %i3280 = getelementptr inbounds [16 x i32], ptr %i3278, i64 0, i64 %i3279
  %i3281 = load i32, ptr %i3280, align 4
  %i3282 = sext i32 %i3281 to i64
  %i3283 = getelementptr inbounds [4096 x i8], ptr %i3277, i64 0, i64 %i3282
  store i8 %i3276, ptr %i3283, align 1
  %i3284 = add nsw i32 %.08, -1
  br label %bb3258, !llvm.loop !27

bb3285:                                           ; preds = %bb3258
  %i3286 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 32
  %i3287 = getelementptr inbounds [16 x i32], ptr %i3286, i64 0, i64 0
  %i3288 = load i32, ptr %i3287, align 4
  %i3289 = add nsw i32 %i3288, -1
  store i32 %i3289, ptr %i3287, align 4
  %i3290 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3291 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 32
  %i3292 = getelementptr inbounds [16 x i32], ptr %i3291, i64 0, i64 0
  %i3293 = load i32, ptr %i3292, align 4
  %i3294 = sext i32 %i3293 to i64
  %i3295 = getelementptr inbounds [4096 x i8], ptr %i3290, i64 0, i64 %i3294
  store i8 %i3235, ptr %i3295, align 1
  %i3296 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 32
  %i3297 = getelementptr inbounds [16 x i32], ptr %i3296, i64 0, i64 0
  %i3298 = load i32, ptr %i3297, align 4
  %i3299 = icmp eq i32 %i3298, 0
  br i1 %i3299, label %bb3301, label %bb3331

bb3301:                                           ; preds = %bb3285, %bb3322
  %.0362 = phi i32 [ %i3328, %bb3322 ], [ 15, %bb3285 ]
  %.0359 = phi i32 [ %.1360, %bb3322 ], [ 4095, %bb3285 ]
  %i3302 = icmp sge i32 %.0362, 0
  br i1 %i3302, label %bb3304, label %bb3331

bb3304:                                           ; preds = %bb3301, %bb3306
  %.0361 = phi i32 [ %i3321, %bb3306 ], [ 15, %bb3301 ]
  %.1360 = phi i32 [ %i3319, %bb3306 ], [ %.0359, %bb3301 ]
  %i3305 = icmp sge i32 %.0361, 0
  br i1 %i3305, label %bb3306, label %bb3322

bb3306:                                           ; preds = %bb3304
  %i3307 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3308 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 32
  %i3309 = sext i32 %.0362 to i64
  %i3310 = getelementptr inbounds [16 x i32], ptr %i3308, i64 0, i64 %i3309
  %i3311 = load i32, ptr %i3310, align 4
  %i3312 = add nsw i32 %i3311, %.0361
  %i3313 = sext i32 %i3312 to i64
  %i3314 = getelementptr inbounds [4096 x i8], ptr %i3307, i64 0, i64 %i3313
  %i3315 = load i8, ptr %i3314, align 1
  %i3316 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 31
  %i3317 = sext i32 %.1360 to i64
  %i3318 = getelementptr inbounds [4096 x i8], ptr %i3316, i64 0, i64 %i3317
  store i8 %i3315, ptr %i3318, align 1
  %i3319 = add nsw i32 %.1360, -1
  %i3321 = add nsw i32 %.0361, -1
  br label %bb3304, !llvm.loop !28

bb3322:                                           ; preds = %bb3304
  %i3323 = add nsw i32 %.1360, 1
  %i3324 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 32
  %i3325 = sext i32 %.0362 to i64
  %i3326 = getelementptr inbounds [16 x i32], ptr %i3324, i64 0, i64 %i3325
  store i32 %i3323, ptr %i3326, align 4
  %i3328 = add nsw i32 %.0362, -1
  br label %bb3301, !llvm.loop !29

bb3331:                                           ; preds = %bb3285, %bb3301, %bb3220
  %.02 = phi i8 [ %i3164, %bb3220 ], [ %i3235, %bb3301 ], [ %i3235, %bb3285 ]
  %i3332 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 16
  %i3333 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 30
  %i3334 = zext i8 %.02 to i64
  %i3335 = getelementptr inbounds [256 x i8], ptr %i3333, i64 0, i64 %i3334
  %i3336 = load i8, ptr %i3335, align 1
  %i3337 = zext i8 %i3336 to i64
  %i3338 = getelementptr inbounds [256 x i32], ptr %i3332, i64 0, i64 %i3337
  %i3339 = load i32, ptr %i3338, align 4
  %i3340 = add nsw i32 %i3339, 1
  store i32 %i3340, ptr %i3338, align 4
  %i3341 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 10
  %i3342 = load i8, ptr %i3341, align 4
  %i3343 = icmp ne i8 %i3342, 0
  br i1 %i3343, label %bb3344, label %bb3354

bb3344:                                           ; preds = %bb3331
  %i3345 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 30
  %i3346 = zext i8 %.02 to i64
  %i3347 = getelementptr inbounds [256 x i8], ptr %i3345, i64 0, i64 %i3346
  %i3348 = load i8, ptr %i3347, align 1
  %i3349 = zext i8 %i3348 to i16
  %i3350 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i3351 = load ptr, ptr %i3350, align 8
  %i3352 = sext i32 %.3194 to i64
  %i3353 = getelementptr inbounds i16, ptr %i3351, i64 %i3352
  store i16 %i3349, ptr %i3353, align 2
  br label %bb3364

bb3354:                                           ; preds = %bb3331
  %i3355 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 30
  %i3356 = zext i8 %.02 to i64
  %i3357 = getelementptr inbounds [256 x i8], ptr %i3355, i64 0, i64 %i3356
  %i3358 = load i8, ptr %i3357, align 1
  %i3359 = zext i8 %i3358 to i32
  %i3360 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 20
  %i3361 = load ptr, ptr %i3360, align 8
  %i3362 = sext i32 %.3194 to i64
  %i3363 = getelementptr inbounds i32, ptr %i3361, i64 %i3362
  store i32 %i3359, ptr %i3363, align 4
  br label %bb3364

bb3364:                                           ; preds = %bb3354, %bb3344
  %i3365 = add nsw i32 %.3194, 1
  %i3366 = icmp eq i32 %.4159, 0
  br i1 %i3366, label %bb3367, label %bb3393

bb3367:                                           ; preds = %bb3364
  %i3368 = add nsw i32 %.4144, 1
  %i3369 = icmp sge i32 %i3368, %.13119
  br i1 %i3369, label %bb4780, label %bb3371

bb3371:                                           ; preds = %bb3367
  %i3372 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 33
  %i3373 = sext i32 %i3368 to i64
  %i3374 = getelementptr inbounds [18002 x i8], ptr %i3372, i64 0, i64 %i3373
  %i3375 = load i8, ptr %i3374, align 1
  %i3376 = zext i8 %i3375 to i32
  %i3377 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 39
  %i3378 = sext i32 %i3376 to i64
  %i3379 = getelementptr inbounds [6 x i32], ptr %i3377, i64 0, i64 %i3378
  %i3380 = load i32, ptr %i3379, align 4
  %i3381 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 36
  %i3382 = sext i32 %i3376 to i64
  %i3383 = getelementptr inbounds [6 x [258 x i32]], ptr %i3381, i64 0, i64 %i3382
  %i3384 = getelementptr inbounds [258 x i32], ptr %i3383, i64 0, i64 0
  %i3385 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 38
  %i3386 = sext i32 %i3376 to i64
  %i3387 = getelementptr inbounds [6 x [258 x i32]], ptr %i3385, i64 0, i64 %i3386
  %i3388 = getelementptr inbounds [258 x i32], ptr %i3387, i64 0, i64 0
  %i3389 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 37
  %i3390 = sext i32 %i3376 to i64
  %i3391 = getelementptr inbounds [6 x [258 x i32]], ptr %i3389, i64 0, i64 %i3390
  %i3392 = getelementptr inbounds [258 x i32], ptr %i3391, i64 0, i64 0
  br label %bb3393

bb3393:                                           ; preds = %bb3371, %bb3364
  %.10354 = phi ptr [ %i3388, %bb3371 ], [ %.4348, %bb3364 ]
  %.10339 = phi ptr [ %i3392, %bb3371 ], [ %.4333, %bb3364 ]
  %.10324 = phi ptr [ %i3384, %bb3371 ], [ %.4318, %bb3364 ]
  %.10309 = phi i32 [ %i3380, %bb3371 ], [ %.4303, %bb3364 ]
  %.10294 = phi i32 [ %i3376, %bb3371 ], [ %.4288, %bb3364 ]
  %.10165 = phi i32 [ 50, %bb3371 ], [ %.4159, %bb3364 ]
  %.10150 = phi i32 [ %i3368, %bb3371 ], [ %.4144, %bb3364 ]
  %i3394 = add nsw i32 %.10165, -1
  br label %bb3395

bb3395:                                           ; preds = %bb3393, %bb399
  %.11355 = phi ptr [ %.10354, %bb3393 ], [ %i447, %bb399 ]
  %.11340 = phi ptr [ %.10339, %bb3393 ], [ %i445, %bb399 ]
  %.11325 = phi ptr [ %.10324, %bb3393 ], [ %i443, %bb399 ]
  %.11310 = phi i32 [ %.10309, %bb3393 ], [ %i441, %bb399 ]
  %.11295 = phi i32 [ %.10294, %bb3393 ], [ %i439, %bb399 ]
  %.7280 = phi i32 [ %.2275, %bb3393 ], [ %i437, %bb399 ]
  %.7268 = phi i32 [ %.2263, %bb3393 ], [ %i435, %bb399 ]
  %.8257 = phi i32 [ %.10309, %bb3393 ], [ %i433, %bb399 ]
  %.15244 = phi i32 [ %.10239, %bb3393 ], [ %i429, %bb399 ]
  %.5225 = phi i32 [ %.0220, %bb3393 ], [ %i427, %bb399 ]
  %.10216 = phi i32 [ %.0206, %bb3393 ], [ %i425, %bb399 ]
  %.11202 = phi i32 [ %i3365, %bb3393 ], [ %i423, %bb399 ]
  %.8187 = phi i32 [ %.3182, %bb3393 ], [ %i421, %bb399 ]
  %.5175 = phi i32 [ %.0170, %bb3393 ], [ %i419, %bb399 ]
  %.11166 = phi i32 [ %i3394, %bb3393 ], [ %i417, %bb399 ]
  %.11151 = phi i32 [ %.10150, %bb3393 ], [ %i415, %bb399 ]
  %.8136 = phi i32 [ %.3131, %bb3393 ], [ %i413, %bb399 ]
  %.18124 = phi i32 [ %.13119, %bb3393 ], [ %i411, %bb399 ]
  %.18102 = phi i32 [ %.1397, %bb3393 ], [ %i409, %bb399 ]
  %.1980 = phi i32 [ %.1475, %bb3393 ], [ %i407, %bb399 ]
  %.1557 = phi i32 [ %.1052, %bb3393 ], [ %i405, %bb399 ]
  %.2336 = phi i32 [ %.1831, %bb3393 ], [ %i403, %bb399 ]
  %.29 = phi i32 [ %.24, %bb3393 ], [ %i401, %bb399 ]
  %i3396 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 40, ptr %i3396, align 8
  br label %bb3397

bb3397:                                           ; preds = %bb3462, %bb3395
  %i3398 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i3399 = load i32, ptr %i3398, align 4
  %i3400 = icmp sge i32 %i3399, %.8257
  br i1 %i3400, label %bb3401, label %bb3414

bb3401:                                           ; preds = %bb3397
  %i3402 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i3403 = load i32, ptr %i3402, align 8
  %i3404 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i3405 = load i32, ptr %i3404, align 4
  %i3406 = sub nsw i32 %i3405, %.8257
  %i3407 = lshr i32 %i3403, %i3406
  %i3408 = shl i32 1, %.8257
  %i3409 = sub nsw i32 %i3408, 1
  %i3410 = and i32 %i3407, %i3409
  %i3411 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i3412 = load i32, ptr %i3411, align 4
  %i3413 = sub nsw i32 %i3412, %.8257
  store i32 %i3413, ptr %i3411, align 4
  br label %bb3464

bb3414:                                           ; preds = %bb3397
  %i3415 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3416 = load ptr, ptr %i3415, align 8
  %i3417 = getelementptr inbounds %struct.bz_stream, ptr %i3416, i32 0, i32 1
  %i3418 = load i32, ptr %i3417, align 8
  %i3419 = icmp eq i32 %i3418, 0
  br i1 %i3419, label %bb4780, label %bb3421

bb3421:                                           ; preds = %bb3414
  %i3422 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i3423 = load i32, ptr %i3422, align 8
  %i3424 = shl i32 %i3423, 8
  %i3425 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3426 = load ptr, ptr %i3425, align 8
  %i3427 = getelementptr inbounds %struct.bz_stream, ptr %i3426, i32 0, i32 0
  %i3428 = load ptr, ptr %i3427, align 8
  %i3429 = load i8, ptr %i3428, align 1
  %i3430 = zext i8 %i3429 to i32
  %i3431 = or i32 %i3424, %i3430
  %i3432 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i3431, ptr %i3432, align 8
  %i3433 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i3434 = load i32, ptr %i3433, align 4
  %i3435 = add nsw i32 %i3434, 8
  store i32 %i3435, ptr %i3433, align 4
  %i3436 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3437 = load ptr, ptr %i3436, align 8
  %i3438 = getelementptr inbounds %struct.bz_stream, ptr %i3437, i32 0, i32 0
  %i3439 = load ptr, ptr %i3438, align 8
  %i3440 = getelementptr inbounds i8, ptr %i3439, i32 1
  store ptr %i3440, ptr %i3438, align 8
  %i3441 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3442 = load ptr, ptr %i3441, align 8
  %i3443 = getelementptr inbounds %struct.bz_stream, ptr %i3442, i32 0, i32 1
  %i3444 = load i32, ptr %i3443, align 8
  %i3445 = add i32 %i3444, -1
  store i32 %i3445, ptr %i3443, align 8
  %i3446 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3447 = load ptr, ptr %i3446, align 8
  %i3448 = getelementptr inbounds %struct.bz_stream, ptr %i3447, i32 0, i32 2
  %i3449 = load i32, ptr %i3448, align 4
  %i3450 = add i32 %i3449, 1
  store i32 %i3450, ptr %i3448, align 4
  %i3451 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3452 = load ptr, ptr %i3451, align 8
  %i3453 = getelementptr inbounds %struct.bz_stream, ptr %i3452, i32 0, i32 2
  %i3454 = load i32, ptr %i3453, align 4
  %i3455 = icmp eq i32 %i3454, 0
  br i1 %i3455, label %bb3456, label %bb3462

bb3456:                                           ; preds = %bb3421
  %i3457 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3458 = load ptr, ptr %i3457, align 8
  %i3459 = getelementptr inbounds %struct.bz_stream, ptr %i3458, i32 0, i32 3
  %i3460 = load i32, ptr %i3459, align 8
  %i3461 = add i32 %i3460, 1
  store i32 %i3461, ptr %i3459, align 8
  br label %bb3462

bb3462:                                           ; preds = %bb3456, %bb3421
  br label %bb3397

bb3464:                                           ; preds = %bb3481, %bb3401
  %.12356 = phi ptr [ %.13357, %bb3481 ], [ %.11355, %bb3401 ]
  %.12341 = phi ptr [ %.13342, %bb3481 ], [ %.11340, %bb3401 ]
  %.12326 = phi ptr [ %.13327, %bb3481 ], [ %.11325, %bb3401 ]
  %.12311 = phi i32 [ %.13312, %bb3481 ], [ %.11310, %bb3401 ]
  %.12296 = phi i32 [ %.13297, %bb3481 ], [ %.11295, %bb3401 ]
  %.8281 = phi i32 [ %i3488, %bb3481 ], [ %.7280, %bb3401 ]
  %.8269 = phi i32 [ %i3543, %bb3481 ], [ %i3410, %bb3401 ]
  %.9258 = phi i32 [ %.10259, %bb3481 ], [ %.8257, %bb3401 ]
  %.16245 = phi i32 [ %.17246, %bb3481 ], [ %.15244, %bb3401 ]
  %.6226 = phi i32 [ %.7227, %bb3481 ], [ %.5225, %bb3401 ]
  %.11217 = phi i32 [ %.12218, %bb3481 ], [ %.10216, %bb3401 ]
  %.12203 = phi i32 [ %.13204, %bb3481 ], [ %.11202, %bb3401 ]
  %.9188 = phi i32 [ %.10189, %bb3481 ], [ %.8187, %bb3401 ]
  %.6176 = phi i32 [ %.7177, %bb3481 ], [ %.5175, %bb3401 ]
  %.12167 = phi i32 [ %.13168, %bb3481 ], [ %.11166, %bb3401 ]
  %.12152 = phi i32 [ %.13153, %bb3481 ], [ %.11151, %bb3401 ]
  %.9137 = phi i32 [ %.10138, %bb3481 ], [ %.8136, %bb3401 ]
  %.19125 = phi i32 [ %.20126, %bb3481 ], [ %.18124, %bb3401 ]
  %.19103 = phi i32 [ %.20104, %bb3481 ], [ %.18102, %bb3401 ]
  %.2081 = phi i32 [ %.2182, %bb3481 ], [ %.1980, %bb3401 ]
  %.1658 = phi i32 [ %.1759, %bb3481 ], [ %.1557, %bb3401 ]
  %.2437 = phi i32 [ %.2538, %bb3481 ], [ %.2336, %bb3401 ]
  %.30 = phi i32 [ %.31, %bb3481 ], [ %.29, %bb3401 ]
  %i3465 = icmp sgt i32 %.9258, 20
  br i1 %i3465, label %bb4780, label %bb3467

bb3467:                                           ; preds = %bb3464
  %i3468 = sext i32 %.9258 to i64
  %i3469 = getelementptr inbounds i32, ptr %.12326, i64 %i3468
  %i3470 = load i32, ptr %i3469, align 4
  %i3471 = icmp sle i32 %.8269, %i3470
  br i1 %i3471, label %bb3544, label %bb3473

bb3473:                                           ; preds = %bb3467
  %i3474 = add nsw i32 %.9258, 1
  br label %bb3475

bb3475:                                           ; preds = %bb3473, %bb399
  %.13357 = phi ptr [ %i447, %bb399 ], [ %.12356, %bb3473 ]
  %.13342 = phi ptr [ %i445, %bb399 ], [ %.12341, %bb3473 ]
  %.13327 = phi ptr [ %i443, %bb399 ], [ %.12326, %bb3473 ]
  %.13312 = phi i32 [ %i441, %bb399 ], [ %.12311, %bb3473 ]
  %.13297 = phi i32 [ %i439, %bb399 ], [ %.12296, %bb3473 ]
  %.9282 = phi i32 [ %i437, %bb399 ], [ %.8281, %bb3473 ]
  %.9270 = phi i32 [ %i435, %bb399 ], [ %.8269, %bb3473 ]
  %.10259 = phi i32 [ %i433, %bb399 ], [ %i3474, %bb3473 ]
  %.17246 = phi i32 [ %i429, %bb399 ], [ %.16245, %bb3473 ]
  %.7227 = phi i32 [ %i427, %bb399 ], [ %.6226, %bb3473 ]
  %.12218 = phi i32 [ %i425, %bb399 ], [ %.11217, %bb3473 ]
  %.13204 = phi i32 [ %i423, %bb399 ], [ %.12203, %bb3473 ]
  %.10189 = phi i32 [ %i421, %bb399 ], [ %.9188, %bb3473 ]
  %.7177 = phi i32 [ %i419, %bb399 ], [ %.6176, %bb3473 ]
  %.13168 = phi i32 [ %i417, %bb399 ], [ %.12167, %bb3473 ]
  %.13153 = phi i32 [ %i415, %bb399 ], [ %.12152, %bb3473 ]
  %.10138 = phi i32 [ %i413, %bb399 ], [ %.9137, %bb3473 ]
  %.20126 = phi i32 [ %i411, %bb399 ], [ %.19125, %bb3473 ]
  %.20104 = phi i32 [ %i409, %bb399 ], [ %.19103, %bb3473 ]
  %.2182 = phi i32 [ %i407, %bb399 ], [ %.2081, %bb3473 ]
  %.1759 = phi i32 [ %i405, %bb399 ], [ %.1658, %bb3473 ]
  %.2538 = phi i32 [ %i403, %bb399 ], [ %.2437, %bb3473 ]
  %.31 = phi i32 [ %i401, %bb399 ], [ %.30, %bb3473 ]
  %i3476 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 41, ptr %i3476, align 8
  br label %bb3477

bb3477:                                           ; preds = %bb3540, %bb3475
  %i3478 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i3479 = load i32, ptr %i3478, align 4
  %i3480 = icmp sge i32 %i3479, 1
  br i1 %i3480, label %bb3481, label %bb3492

bb3481:                                           ; preds = %bb3477
  %i3482 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i3483 = load i32, ptr %i3482, align 8
  %i3484 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i3485 = load i32, ptr %i3484, align 4
  %i3486 = sub nsw i32 %i3485, 1
  %i3487 = lshr i32 %i3483, %i3486
  %i3488 = and i32 %i3487, 1
  %i3489 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i3490 = load i32, ptr %i3489, align 4
  %i3491 = sub nsw i32 %i3490, 1
  store i32 %i3491, ptr %i3489, align 4
  %i3542 = shl i32 %.9270, 1
  %i3543 = or i32 %i3542, %i3488
  br label %bb3464

bb3492:                                           ; preds = %bb3477
  %i3493 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3494 = load ptr, ptr %i3493, align 8
  %i3495 = getelementptr inbounds %struct.bz_stream, ptr %i3494, i32 0, i32 1
  %i3496 = load i32, ptr %i3495, align 8
  %i3497 = icmp eq i32 %i3496, 0
  br i1 %i3497, label %bb4780, label %bb3499

bb3499:                                           ; preds = %bb3492
  %i3500 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i3501 = load i32, ptr %i3500, align 8
  %i3502 = shl i32 %i3501, 8
  %i3503 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3504 = load ptr, ptr %i3503, align 8
  %i3505 = getelementptr inbounds %struct.bz_stream, ptr %i3504, i32 0, i32 0
  %i3506 = load ptr, ptr %i3505, align 8
  %i3507 = load i8, ptr %i3506, align 1
  %i3508 = zext i8 %i3507 to i32
  %i3509 = or i32 %i3502, %i3508
  %i3510 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i3509, ptr %i3510, align 8
  %i3511 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i3512 = load i32, ptr %i3511, align 4
  %i3513 = add nsw i32 %i3512, 8
  store i32 %i3513, ptr %i3511, align 4
  %i3514 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3515 = load ptr, ptr %i3514, align 8
  %i3516 = getelementptr inbounds %struct.bz_stream, ptr %i3515, i32 0, i32 0
  %i3517 = load ptr, ptr %i3516, align 8
  %i3518 = getelementptr inbounds i8, ptr %i3517, i32 1
  store ptr %i3518, ptr %i3516, align 8
  %i3519 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3520 = load ptr, ptr %i3519, align 8
  %i3521 = getelementptr inbounds %struct.bz_stream, ptr %i3520, i32 0, i32 1
  %i3522 = load i32, ptr %i3521, align 8
  %i3523 = add i32 %i3522, -1
  store i32 %i3523, ptr %i3521, align 8
  %i3524 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3525 = load ptr, ptr %i3524, align 8
  %i3526 = getelementptr inbounds %struct.bz_stream, ptr %i3525, i32 0, i32 2
  %i3527 = load i32, ptr %i3526, align 4
  %i3528 = add i32 %i3527, 1
  store i32 %i3528, ptr %i3526, align 4
  %i3529 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3530 = load ptr, ptr %i3529, align 8
  %i3531 = getelementptr inbounds %struct.bz_stream, ptr %i3530, i32 0, i32 2
  %i3532 = load i32, ptr %i3531, align 4
  %i3533 = icmp eq i32 %i3532, 0
  br i1 %i3533, label %bb3534, label %bb3540

bb3534:                                           ; preds = %bb3499
  %i3535 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i3536 = load ptr, ptr %i3535, align 8
  %i3537 = getelementptr inbounds %struct.bz_stream, ptr %i3536, i32 0, i32 3
  %i3538 = load i32, ptr %i3537, align 8
  %i3539 = add i32 %i3538, 1
  store i32 %i3539, ptr %i3537, align 8
  br label %bb3540

bb3540:                                           ; preds = %bb3534, %bb3499
  br label %bb3477

bb3544:                                           ; preds = %bb3467
  %i3545 = sext i32 %.9258 to i64
  %i3546 = getelementptr inbounds i32, ptr %.12341, i64 %i3545
  %i3547 = load i32, ptr %i3546, align 4
  %i3548 = sub nsw i32 %.8269, %i3547
  %i3549 = icmp slt i32 %i3548, 0
  br i1 %i3549, label %bb4780, label %bb3550

bb3550:                                           ; preds = %bb3544
  %i3551 = sext i32 %.9258 to i64
  %i3552 = getelementptr inbounds i32, ptr %.12341, i64 %i3551
  %i3553 = load i32, ptr %i3552, align 4
  %i3554 = sub nsw i32 %.8269, %i3553
  %i3555 = icmp sge i32 %i3554, 258
  br i1 %i3555, label %bb4780, label %bb3557

bb3557:                                           ; preds = %bb3550
  %i3558 = sext i32 %.9258 to i64
  %i3559 = getelementptr inbounds i32, ptr %.12341, i64 %i3558
  %i3560 = load i32, ptr %i3559, align 4
  %i3561 = sub nsw i32 %.8269, %i3560
  %i3562 = sext i32 %i3561 to i64
  %i3563 = getelementptr inbounds i32, ptr %.12356, i64 %i3562
  %i3564 = load i32, ptr %i3563, align 4
  br label %bb2869

bb3565:                                           ; preds = %bb2869
  %i3566 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 13
  %i3567 = load i32, ptr %i3566, align 8
  %i3568 = icmp slt i32 %i3567, 0
  br i1 %i3568, label %bb4780, label %bb3569

bb3569:                                           ; preds = %bb3565
  %i3570 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 13
  %i3571 = load i32, ptr %i3570, align 8
  %i3572 = icmp sge i32 %i3571, %.3194
  br i1 %i3572, label %bb4780, label %bb3575

bb3575:                                           ; preds = %bb3569, %bb3591
  %.32 = phi i32 [ %i3592, %bb3591 ], [ 0, %bb3569 ]
  %i3576 = icmp sle i32 %.32, 255
  br i1 %i3576, label %bb3577, label %bb3593

bb3577:                                           ; preds = %bb3575
  %i3578 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 16
  %i3579 = sext i32 %.32 to i64
  %i3580 = getelementptr inbounds [256 x i32], ptr %i3578, i64 0, i64 %i3579
  %i3581 = load i32, ptr %i3580, align 4
  %i3582 = icmp slt i32 %i3581, 0
  br i1 %i3582, label %bb4780, label %bb3583

bb3583:                                           ; preds = %bb3577
  %i3584 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 16
  %i3585 = sext i32 %.32 to i64
  %i3586 = getelementptr inbounds [256 x i32], ptr %i3584, i64 0, i64 %i3585
  %i3587 = load i32, ptr %i3586, align 4
  %i3588 = icmp sgt i32 %i3587, %.3194
  br i1 %i3588, label %bb4780, label %bb3591

bb3591:                                           ; preds = %bb3583
  %i3592 = add nsw i32 %.32, 1
  br label %bb3575, !llvm.loop !30

bb3593:                                           ; preds = %bb3575
  %i3594 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i3595 = getelementptr inbounds [257 x i32], ptr %i3594, i64 0, i64 0
  store i32 0, ptr %i3595, align 8
  br label %bb3596

bb3596:                                           ; preds = %bb3598, %bb3593
  %.33 = phi i32 [ 1, %bb3593 ], [ %i3608, %bb3598 ]
  %i3597 = icmp sle i32 %.33, 256
  br i1 %i3597, label %bb3598, label %bb3610

bb3598:                                           ; preds = %bb3596
  %i3599 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 16
  %i3600 = sub nsw i32 %.33, 1
  %i3601 = sext i32 %i3600 to i64
  %i3602 = getelementptr inbounds [256 x i32], ptr %i3599, i64 0, i64 %i3601
  %i3603 = load i32, ptr %i3602, align 4
  %i3604 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i3605 = sext i32 %.33 to i64
  %i3606 = getelementptr inbounds [257 x i32], ptr %i3604, i64 0, i64 %i3605
  store i32 %i3603, ptr %i3606, align 4
  %i3608 = add nsw i32 %.33, 1
  br label %bb3596, !llvm.loop !31

bb3610:                                           ; preds = %bb3596, %bb3612
  %.34 = phi i32 [ %i3624, %bb3612 ], [ 1, %bb3596 ]
  %i3611 = icmp sle i32 %.34, 256
  br i1 %i3611, label %bb3612, label %bb3626

bb3612:                                           ; preds = %bb3610
  %i3613 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i3614 = sub nsw i32 %.34, 1
  %i3615 = sext i32 %i3614 to i64
  %i3616 = getelementptr inbounds [257 x i32], ptr %i3613, i64 0, i64 %i3615
  %i3617 = load i32, ptr %i3616, align 4
  %i3618 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i3619 = sext i32 %.34 to i64
  %i3620 = getelementptr inbounds [257 x i32], ptr %i3618, i64 0, i64 %i3619
  %i3621 = load i32, ptr %i3620, align 4
  %i3622 = add nsw i32 %i3621, %i3617
  store i32 %i3622, ptr %i3620, align 4
  %i3624 = add nsw i32 %.34, 1
  br label %bb3610, !llvm.loop !32

bb3626:                                           ; preds = %bb3610, %bb3642
  %.35 = phi i32 [ %i3643, %bb3642 ], [ 0, %bb3610 ]
  %i3627 = icmp sle i32 %.35, 256
  br i1 %i3627, label %bb3628, label %bb3645

bb3628:                                           ; preds = %bb3626
  %i3629 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i3630 = sext i32 %.35 to i64
  %i3631 = getelementptr inbounds [257 x i32], ptr %i3629, i64 0, i64 %i3630
  %i3632 = load i32, ptr %i3631, align 4
  %i3633 = icmp slt i32 %i3632, 0
  br i1 %i3633, label %bb4780, label %bb3634

bb3634:                                           ; preds = %bb3628
  %i3635 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i3636 = sext i32 %.35 to i64
  %i3637 = getelementptr inbounds [257 x i32], ptr %i3635, i64 0, i64 %i3636
  %i3638 = load i32, ptr %i3637, align 4
  %i3639 = icmp sgt i32 %i3638, %.3194
  br i1 %i3639, label %bb4780, label %bb3642

bb3642:                                           ; preds = %bb3634
  %i3643 = add nsw i32 %.35, 1
  br label %bb3626, !llvm.loop !33

bb3645:                                           ; preds = %bb3626, %bb3660
  %.36 = phi i32 [ %i3661, %bb3660 ], [ 1, %bb3626 ]
  %i3646 = icmp sle i32 %.36, 256
  br i1 %i3646, label %bb3647, label %bb3662

bb3647:                                           ; preds = %bb3645
  %i3648 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i3649 = sub nsw i32 %.36, 1
  %i3650 = sext i32 %i3649 to i64
  %i3651 = getelementptr inbounds [257 x i32], ptr %i3648, i64 0, i64 %i3650
  %i3652 = load i32, ptr %i3651, align 4
  %i3653 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i3654 = sext i32 %.36 to i64
  %i3655 = getelementptr inbounds [257 x i32], ptr %i3653, i64 0, i64 %i3654
  %i3656 = load i32, ptr %i3655, align 4
  %i3657 = icmp sgt i32 %i3652, %i3656
  br i1 %i3657, label %bb4780, label %bb3660

bb3660:                                           ; preds = %bb3647
  %i3661 = add nsw i32 %.36, 1
  br label %bb3645, !llvm.loop !34

bb3662:                                           ; preds = %bb3645
  %i3663 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 3
  store i32 0, ptr %i3663, align 8
  %i3664 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 2
  store i8 0, ptr %i3664, align 4
  %i3665 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 25
  store i32 -1, ptr %i3665, align 8
  %i3666 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 2, ptr %i3666, align 8
  %i3667 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 12
  %i3668 = load i32, ptr %i3667, align 4
  %i3669 = icmp sge i32 %i3668, 2
  br i1 %i3669, label %bb3670, label %bb3673

bb3670:                                           ; preds = %bb3662
  %i3671 = load ptr, ptr @stderr, align 8
  %i3672 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %i3671, ptr noundef @.str.1) #3
  br label %bb3673

bb3673:                                           ; preds = %bb3670, %bb3662
  %i3674 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 10
  %i3675 = load i8, ptr %i3674, align 4
  %i3676 = icmp ne i8 %i3675, 0
  br i1 %i3676, label %bb3678, label %bb3984

bb3678:                                           ; preds = %bb3673, %bb3680
  %.37 = phi i32 [ %i3689, %bb3680 ], [ 0, %bb3673 ]
  %i3679 = icmp sle i32 %.37, 256
  br i1 %i3679, label %bb3680, label %bb3691

bb3680:                                           ; preds = %bb3678
  %i3681 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i3682 = sext i32 %.37 to i64
  %i3683 = getelementptr inbounds [257 x i32], ptr %i3681, i64 0, i64 %i3682
  %i3684 = load i32, ptr %i3683, align 4
  %i3685 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 19
  %i3686 = sext i32 %.37 to i64
  %i3687 = getelementptr inbounds [257 x i32], ptr %i3685, i64 0, i64 %i3686
  store i32 %i3684, ptr %i3687, align 4
  %i3689 = add nsw i32 %.37, 1
  br label %bb3678, !llvm.loop !35

bb3691:                                           ; preds = %bb3678, %bb3755
  %.38 = phi i32 [ %i3762, %bb3755 ], [ 0, %bb3678 ]
  %i3692 = icmp slt i32 %.38, %.3194
  br i1 %i3692, label %bb3693, label %bb3763

bb3693:                                           ; preds = %bb3691
  %i3694 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i3695 = load ptr, ptr %i3694, align 8
  %i3696 = sext i32 %.38 to i64
  %i3697 = getelementptr inbounds i16, ptr %i3695, i64 %i3696
  %i3698 = load i16, ptr %i3697, align 2
  %i3699 = trunc i16 %i3698 to i8
  %i3700 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 19
  %i3701 = zext i8 %i3699 to i64
  %i3702 = getelementptr inbounds [257 x i32], ptr %i3700, i64 0, i64 %i3701
  %i3703 = load i32, ptr %i3702, align 4
  %i3704 = and i32 %i3703, 65535
  %i3705 = trunc i32 %i3704 to i16
  %i3706 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i3707 = load ptr, ptr %i3706, align 8
  %i3708 = sext i32 %.38 to i64
  %i3709 = getelementptr inbounds i16, ptr %i3707, i64 %i3708
  store i16 %i3705, ptr %i3709, align 2
  %i3710 = and i32 %.38, 1
  %i3711 = icmp eq i32 %i3710, 0
  br i1 %i3711, label %bb3712, label %bb3733

bb3712:                                           ; preds = %bb3693
  %i3713 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i3714 = load ptr, ptr %i3713, align 8
  %i3715 = ashr i32 %.38, 1
  %i3716 = sext i32 %i3715 to i64
  %i3717 = getelementptr inbounds i8, ptr %i3714, i64 %i3716
  %i3718 = load i8, ptr %i3717, align 1
  %i3719 = zext i8 %i3718 to i32
  %i3720 = and i32 %i3719, 240
  %i3721 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 19
  %i3722 = zext i8 %i3699 to i64
  %i3723 = getelementptr inbounds [257 x i32], ptr %i3721, i64 0, i64 %i3722
  %i3724 = load i32, ptr %i3723, align 4
  %i3725 = ashr i32 %i3724, 16
  %i3726 = or i32 %i3720, %i3725
  %i3727 = trunc i32 %i3726 to i8
  %i3728 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i3729 = load ptr, ptr %i3728, align 8
  %i3730 = ashr i32 %.38, 1
  %i3731 = sext i32 %i3730 to i64
  %i3732 = getelementptr inbounds i8, ptr %i3729, i64 %i3731
  store i8 %i3727, ptr %i3732, align 1
  br label %bb3755

bb3733:                                           ; preds = %bb3693
  %i3734 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i3735 = load ptr, ptr %i3734, align 8
  %i3736 = ashr i32 %.38, 1
  %i3737 = sext i32 %i3736 to i64
  %i3738 = getelementptr inbounds i8, ptr %i3735, i64 %i3737
  %i3739 = load i8, ptr %i3738, align 1
  %i3740 = zext i8 %i3739 to i32
  %i3741 = and i32 %i3740, 15
  %i3742 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 19
  %i3743 = zext i8 %i3699 to i64
  %i3744 = getelementptr inbounds [257 x i32], ptr %i3742, i64 0, i64 %i3743
  %i3745 = load i32, ptr %i3744, align 4
  %i3746 = ashr i32 %i3745, 16
  %i3747 = shl i32 %i3746, 4
  %i3748 = or i32 %i3741, %i3747
  %i3749 = trunc i32 %i3748 to i8
  %i3750 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i3751 = load ptr, ptr %i3750, align 8
  %i3752 = ashr i32 %.38, 1
  %i3753 = sext i32 %i3752 to i64
  %i3754 = getelementptr inbounds i8, ptr %i3751, i64 %i3753
  store i8 %i3749, ptr %i3754, align 1
  br label %bb3755

bb3755:                                           ; preds = %bb3733, %bb3712
  %i3756 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 19
  %i3757 = zext i8 %i3699 to i64
  %i3758 = getelementptr inbounds [257 x i32], ptr %i3756, i64 0, i64 %i3757
  %i3759 = load i32, ptr %i3758, align 4
  %i3760 = add nsw i32 %i3759, 1
  store i32 %i3760, ptr %i3758, align 4
  %i3762 = add nsw i32 %.38, 1
  br label %bb3691, !llvm.loop !36

bb3763:                                           ; preds = %bb3691
  %i3764 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 13
  %i3765 = load i32, ptr %i3764, align 8
  %i3766 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i3767 = load ptr, ptr %i3766, align 8
  %i3768 = sext i32 %i3765 to i64
  %i3769 = getelementptr inbounds i16, ptr %i3767, i64 %i3768
  %i3770 = load i16, ptr %i3769, align 2
  %i3771 = zext i16 %i3770 to i32
  %i3772 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i3773 = load ptr, ptr %i3772, align 8
  %i3774 = ashr i32 %i3765, 1
  %i3775 = sext i32 %i3774 to i64
  %i3776 = getelementptr inbounds i8, ptr %i3773, i64 %i3775
  %i3777 = load i8, ptr %i3776, align 1
  %i3778 = zext i8 %i3777 to i32
  %i3779 = shl i32 %i3765, 2
  %i3780 = and i32 %i3779, 4
  %i3781 = lshr i32 %i3778, %i3780
  %i3782 = and i32 %i3781, 15
  %i3783 = shl i32 %i3782, 16
  %i3784 = or i32 %i3771, %i3783
  br label %bb3785

bb3785:                                           ; preds = %bb3849, %bb3763
  %.2639 = phi i32 [ %i3784, %bb3763 ], [ %i3804, %bb3849 ]
  %.39 = phi i32 [ %i3765, %bb3763 ], [ %.2639, %bb3849 ]
  %i3786 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i3787 = load ptr, ptr %i3786, align 8
  %i3788 = sext i32 %.2639 to i64
  %i3789 = getelementptr inbounds i16, ptr %i3787, i64 %i3788
  %i3790 = load i16, ptr %i3789, align 2
  %i3791 = zext i16 %i3790 to i32
  %i3792 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i3793 = load ptr, ptr %i3792, align 8
  %i3794 = ashr i32 %.2639, 1
  %i3795 = sext i32 %i3794 to i64
  %i3796 = getelementptr inbounds i8, ptr %i3793, i64 %i3795
  %i3797 = load i8, ptr %i3796, align 1
  %i3798 = zext i8 %i3797 to i32
  %i3799 = shl i32 %.2639, 2
  %i3800 = and i32 %i3799, 4
  %i3801 = lshr i32 %i3798, %i3800
  %i3802 = and i32 %i3801, 15
  %i3803 = shl i32 %i3802, 16
  %i3804 = or i32 %i3791, %i3803
  %i3805 = and i32 %.39, 65535
  %i3806 = trunc i32 %i3805 to i16
  %i3807 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i3808 = load ptr, ptr %i3807, align 8
  %i3809 = sext i32 %.2639 to i64
  %i3810 = getelementptr inbounds i16, ptr %i3808, i64 %i3809
  store i16 %i3806, ptr %i3810, align 2
  %i3811 = and i32 %.2639, 1
  %i3812 = icmp eq i32 %i3811, 0
  br i1 %i3812, label %bb3813, label %bb3830

bb3813:                                           ; preds = %bb3785
  %i3814 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i3815 = load ptr, ptr %i3814, align 8
  %i3816 = ashr i32 %.2639, 1
  %i3817 = sext i32 %i3816 to i64
  %i3818 = getelementptr inbounds i8, ptr %i3815, i64 %i3817
  %i3819 = load i8, ptr %i3818, align 1
  %i3820 = zext i8 %i3819 to i32
  %i3821 = and i32 %i3820, 240
  %i3822 = ashr i32 %.39, 16
  %i3823 = or i32 %i3821, %i3822
  %i3824 = trunc i32 %i3823 to i8
  %i3825 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i3826 = load ptr, ptr %i3825, align 8
  %i3827 = ashr i32 %.2639, 1
  %i3828 = sext i32 %i3827 to i64
  %i3829 = getelementptr inbounds i8, ptr %i3826, i64 %i3828
  store i8 %i3824, ptr %i3829, align 1
  br label %bb3849

bb3830:                                           ; preds = %bb3785
  %i3831 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i3832 = load ptr, ptr %i3831, align 8
  %i3833 = ashr i32 %.2639, 1
  %i3834 = sext i32 %i3833 to i64
  %i3835 = getelementptr inbounds i8, ptr %i3832, i64 %i3834
  %i3836 = load i8, ptr %i3835, align 1
  %i3837 = zext i8 %i3836 to i32
  %i3838 = and i32 %i3837, 15
  %i3839 = ashr i32 %.39, 16
  %i3840 = shl i32 %i3839, 4
  %i3841 = or i32 %i3838, %i3840
  %i3842 = trunc i32 %i3841 to i8
  %i3843 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i3844 = load ptr, ptr %i3843, align 8
  %i3845 = ashr i32 %.2639, 1
  %i3846 = sext i32 %i3845 to i64
  %i3847 = getelementptr inbounds i8, ptr %i3844, i64 %i3846
  store i8 %i3842, ptr %i3847, align 1
  br label %bb3849

bb3849:                                           ; preds = %bb3813, %bb3830
  %i3850 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 13
  %i3851 = load i32, ptr %i3850, align 8
  %i3852 = icmp ne i32 %.2639, %i3851
  br i1 %i3852, label %bb3785, label %bb3853, !llvm.loop !37

bb3853:                                           ; preds = %bb3849
  %i3854 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 13
  %i3855 = load i32, ptr %i3854, align 8
  %i3856 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i3855, ptr %i3856, align 4
  %i3857 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  store i32 0, ptr %i3857, align 4
  %i3858 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 4
  %i3859 = load i8, ptr %i3858, align 4
  %i3860 = icmp ne i8 %i3859, 0
  br i1 %i3860, label %bb3861, label %bb3938

bb3861:                                           ; preds = %bb3853
  %i3862 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  store i32 0, ptr %i3862, align 8
  %i3863 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  store i32 0, ptr %i3863, align 4
  %i3864 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i3865 = load i32, ptr %i3864, align 4
  %i3866 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i3867 = load i32, ptr %i3866, align 8
  %i3868 = mul i32 100000, %i3867
  %i3869 = icmp uge i32 %i3865, %i3868
  br i1 %i3869, label %bb4805, label %bb3871

bb3871:                                           ; preds = %bb3861
  %i3872 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i3873 = load i32, ptr %i3872, align 4
  %i3874 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i3875 = getelementptr inbounds [257 x i32], ptr %i3874, i64 0, i64 0
  %i3876 = call i32 @BZ2_indexIntoF(i32 noundef %i3873, ptr noundef %i3875)
  %i3877 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %i3876, ptr %i3877, align 8
  %i3878 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i3879 = load ptr, ptr %i3878, align 8
  %i3880 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i3881 = load i32, ptr %i3880, align 4
  %i3882 = zext i32 %i3881 to i64
  %i3883 = getelementptr inbounds i16, ptr %i3879, i64 %i3882
  %i3884 = load i16, ptr %i3883, align 2
  %i3885 = zext i16 %i3884 to i32
  %i3886 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i3887 = load ptr, ptr %i3886, align 8
  %i3888 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i3889 = load i32, ptr %i3888, align 4
  %i3890 = lshr i32 %i3889, 1
  %i3891 = zext i32 %i3890 to i64
  %i3892 = getelementptr inbounds i8, ptr %i3887, i64 %i3891
  %i3893 = load i8, ptr %i3892, align 1
  %i3894 = zext i8 %i3893 to i32
  %i3895 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i3896 = load i32, ptr %i3895, align 4
  %i3897 = shl i32 %i3896, 2
  %i3898 = and i32 %i3897, 4
  %i3899 = lshr i32 %i3894, %i3898
  %i3900 = and i32 %i3899, 15
  %i3901 = shl i32 %i3900, 16
  %i3902 = or i32 %i3885, %i3901
  %i3903 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i3902, ptr %i3903, align 4
  %i3904 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i3905 = load i32, ptr %i3904, align 4
  %i3906 = add nsw i32 %i3905, 1
  store i32 %i3906, ptr %i3904, align 4
  %i3907 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i3908 = load i32, ptr %i3907, align 8
  %i3909 = icmp eq i32 %i3908, 0
  br i1 %i3909, label %bb3910, label %bb3926

bb3910:                                           ; preds = %bb3871
  %i3911 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i3912 = load i32, ptr %i3911, align 4
  %i3913 = sext i32 %i3912 to i64
  %i3914 = getelementptr inbounds [512 x i32], ptr @BZ2_rNums, i64 0, i64 %i3913
  %i3915 = load i32, ptr %i3914, align 4
  %i3916 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  store i32 %i3915, ptr %i3916, align 8
  %i3917 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i3918 = load i32, ptr %i3917, align 4
  %i3919 = add nsw i32 %i3918, 1
  store i32 %i3919, ptr %i3917, align 4
  %i3920 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i3921 = load i32, ptr %i3920, align 4
  %i3922 = icmp eq i32 %i3921, 512
  br i1 %i3922, label %bb3923, label %bb3926

bb3923:                                           ; preds = %bb3910
  %i3924 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  store i32 0, ptr %i3924, align 4
  br label %bb3926

bb3926:                                           ; preds = %bb3910, %bb3923, %bb3871
  %i3927 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i3928 = load i32, ptr %i3927, align 8
  %i3929 = add nsw i32 %i3928, -1
  store i32 %i3929, ptr %i3927, align 8
  %i3930 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i3931 = load i32, ptr %i3930, align 8
  %i3932 = icmp eq i32 %i3931, 1
  %i3933 = zext i1 %i3932 to i64
  %i3934 = select i1 %i3932, i32 1, i32 0
  %i3935 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i3936 = load i32, ptr %i3935, align 8
  %i3937 = xor i32 %i3936, %i3934
  store i32 %i3937, ptr %i3935, align 8
  br label %bb4780

bb3938:                                           ; preds = %bb3853
  %i3939 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i3940 = load i32, ptr %i3939, align 4
  %i3941 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i3942 = load i32, ptr %i3941, align 8
  %i3943 = mul i32 100000, %i3942
  %i3944 = icmp uge i32 %i3940, %i3943
  br i1 %i3944, label %bb4805, label %bb3946

bb3946:                                           ; preds = %bb3938
  %i3947 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i3948 = load i32, ptr %i3947, align 4
  %i3949 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i3950 = getelementptr inbounds [257 x i32], ptr %i3949, i64 0, i64 0
  %i3951 = call i32 @BZ2_indexIntoF(i32 noundef %i3948, ptr noundef %i3950)
  %i3952 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %i3951, ptr %i3952, align 8
  %i3953 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 21
  %i3954 = load ptr, ptr %i3953, align 8
  %i3955 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i3956 = load i32, ptr %i3955, align 4
  %i3957 = zext i32 %i3956 to i64
  %i3958 = getelementptr inbounds i16, ptr %i3954, i64 %i3957
  %i3959 = load i16, ptr %i3958, align 2
  %i3960 = zext i16 %i3959 to i32
  %i3961 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 22
  %i3962 = load ptr, ptr %i3961, align 8
  %i3963 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i3964 = load i32, ptr %i3963, align 4
  %i3965 = lshr i32 %i3964, 1
  %i3966 = zext i32 %i3965 to i64
  %i3967 = getelementptr inbounds i8, ptr %i3962, i64 %i3966
  %i3968 = load i8, ptr %i3967, align 1
  %i3969 = zext i8 %i3968 to i32
  %i3970 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i3971 = load i32, ptr %i3970, align 4
  %i3972 = shl i32 %i3971, 2
  %i3973 = and i32 %i3972, 4
  %i3974 = lshr i32 %i3969, %i3973
  %i3975 = and i32 %i3974, 15
  %i3976 = shl i32 %i3975, 16
  %i3977 = or i32 %i3960, %i3976
  %i3978 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i3977, ptr %i3978, align 4
  %i3979 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i3980 = load i32, ptr %i3979, align 4
  %i3981 = add nsw i32 %i3980, 1
  store i32 %i3981, ptr %i3979, align 4
  br label %bb4780

bb3984:                                           ; preds = %bb3673, %bb3986
  %.40 = phi i32 [ %i4011, %bb3986 ], [ 0, %bb3673 ]
  %i3985 = icmp slt i32 %.40, %.3194
  br i1 %i3985, label %bb3986, label %bb4012

bb3986:                                           ; preds = %bb3984
  %i3987 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 20
  %i3988 = load ptr, ptr %i3987, align 8
  %i3989 = sext i32 %.40 to i64
  %i3990 = getelementptr inbounds i32, ptr %i3988, i64 %i3989
  %i3991 = load i32, ptr %i3990, align 4
  %i3992 = and i32 %i3991, 255
  %i3993 = trunc i32 %i3992 to i8
  %i3994 = shl i32 %.40, 8
  %i3995 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 20
  %i3996 = load ptr, ptr %i3995, align 8
  %i3997 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i3998 = zext i8 %i3993 to i64
  %i3999 = getelementptr inbounds [257 x i32], ptr %i3997, i64 0, i64 %i3998
  %i4000 = load i32, ptr %i3999, align 4
  %i4001 = sext i32 %i4000 to i64
  %i4002 = getelementptr inbounds i32, ptr %i3996, i64 %i4001
  %i4003 = load i32, ptr %i4002, align 4
  %i4004 = or i32 %i4003, %i3994
  store i32 %i4004, ptr %i4002, align 4
  %i4005 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 18
  %i4006 = zext i8 %i3993 to i64
  %i4007 = getelementptr inbounds [257 x i32], ptr %i4005, i64 0, i64 %i4006
  %i4008 = load i32, ptr %i4007, align 4
  %i4009 = add nsw i32 %i4008, 1
  store i32 %i4009, ptr %i4007, align 4
  %i4011 = add nsw i32 %.40, 1
  br label %bb3984, !llvm.loop !38

bb4012:                                           ; preds = %bb3984
  %i4013 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 20
  %i4014 = load ptr, ptr %i4013, align 8
  %i4015 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 13
  %i4016 = load i32, ptr %i4015, align 8
  %i4017 = sext i32 %i4016 to i64
  %i4018 = getelementptr inbounds i32, ptr %i4014, i64 %i4017
  %i4019 = load i32, ptr %i4018, align 4
  %i4020 = lshr i32 %i4019, 8
  %i4021 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i4020, ptr %i4021, align 4
  %i4022 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  store i32 0, ptr %i4022, align 4
  %i4023 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 4
  %i4024 = load i8, ptr %i4023, align 4
  %i4025 = icmp ne i8 %i4024, 0
  br i1 %i4025, label %bb4026, label %bb4088

bb4026:                                           ; preds = %bb4012
  %i4027 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  store i32 0, ptr %i4027, align 8
  %i4028 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  store i32 0, ptr %i4028, align 4
  %i4029 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i4030 = load i32, ptr %i4029, align 4
  %i4031 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i4032 = load i32, ptr %i4031, align 8
  %i4033 = mul i32 100000, %i4032
  %i4034 = icmp uge i32 %i4030, %i4033
  br i1 %i4034, label %bb4805, label %bb4036

bb4036:                                           ; preds = %bb4026
  %i4037 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 20
  %i4038 = load ptr, ptr %i4037, align 8
  %i4039 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i4040 = load i32, ptr %i4039, align 4
  %i4041 = zext i32 %i4040 to i64
  %i4042 = getelementptr inbounds i32, ptr %i4038, i64 %i4041
  %i4043 = load i32, ptr %i4042, align 4
  %i4044 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i4043, ptr %i4044, align 4
  %i4045 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i4046 = load i32, ptr %i4045, align 4
  %i4047 = and i32 %i4046, 255
  %i4048 = trunc i32 %i4047 to i8
  %i4049 = zext i8 %i4048 to i32
  %i4050 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %i4049, ptr %i4050, align 8
  %i4051 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i4052 = load i32, ptr %i4051, align 4
  %i4053 = lshr i32 %i4052, 8
  store i32 %i4053, ptr %i4051, align 4
  %i4054 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i4055 = load i32, ptr %i4054, align 4
  %i4056 = add nsw i32 %i4055, 1
  store i32 %i4056, ptr %i4054, align 4
  %i4057 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i4058 = load i32, ptr %i4057, align 8
  %i4059 = icmp eq i32 %i4058, 0
  br i1 %i4059, label %bb4060, label %bb4076

bb4060:                                           ; preds = %bb4036
  %i4061 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i4062 = load i32, ptr %i4061, align 4
  %i4063 = sext i32 %i4062 to i64
  %i4064 = getelementptr inbounds [512 x i32], ptr @BZ2_rNums, i64 0, i64 %i4063
  %i4065 = load i32, ptr %i4064, align 4
  %i4066 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  store i32 %i4065, ptr %i4066, align 8
  %i4067 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i4068 = load i32, ptr %i4067, align 4
  %i4069 = add nsw i32 %i4068, 1
  store i32 %i4069, ptr %i4067, align 4
  %i4070 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  %i4071 = load i32, ptr %i4070, align 4
  %i4072 = icmp eq i32 %i4071, 512
  br i1 %i4072, label %bb4073, label %bb4076

bb4073:                                           ; preds = %bb4060
  %i4074 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 6
  store i32 0, ptr %i4074, align 4
  br label %bb4076

bb4076:                                           ; preds = %bb4060, %bb4073, %bb4036
  %i4077 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i4078 = load i32, ptr %i4077, align 8
  %i4079 = add nsw i32 %i4078, -1
  store i32 %i4079, ptr %i4077, align 8
  %i4080 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 5
  %i4081 = load i32, ptr %i4080, align 8
  %i4082 = icmp eq i32 %i4081, 1
  %i4083 = zext i1 %i4082 to i64
  %i4084 = select i1 %i4082, i32 1, i32 0
  %i4085 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  %i4086 = load i32, ptr %i4085, align 8
  %i4087 = xor i32 %i4086, %i4084
  store i32 %i4087, ptr %i4085, align 8
  br label %bb4780

bb4088:                                           ; preds = %bb4012
  %i4089 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i4090 = load i32, ptr %i4089, align 4
  %i4091 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 9
  %i4092 = load i32, ptr %i4091, align 8
  %i4093 = mul i32 100000, %i4092
  %i4094 = icmp uge i32 %i4090, %i4093
  br i1 %i4094, label %bb4805, label %bb4096

bb4096:                                           ; preds = %bb4088
  %i4097 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 20
  %i4098 = load ptr, ptr %i4097, align 8
  %i4099 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i4100 = load i32, ptr %i4099, align 4
  %i4101 = zext i32 %i4100 to i64
  %i4102 = getelementptr inbounds i32, ptr %i4098, i64 %i4101
  %i4103 = load i32, ptr %i4102, align 4
  %i4104 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  store i32 %i4103, ptr %i4104, align 4
  %i4105 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i4106 = load i32, ptr %i4105, align 4
  %i4107 = and i32 %i4106, 255
  %i4108 = trunc i32 %i4107 to i8
  %i4109 = zext i8 %i4108 to i32
  %i4110 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 15
  store i32 %i4109, ptr %i4110, align 8
  %i4111 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 14
  %i4112 = load i32, ptr %i4111, align 4
  %i4113 = lshr i32 %i4112, 8
  store i32 %i4113, ptr %i4111, align 4
  %i4114 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 17
  %i4115 = load i32, ptr %i4114, align 4
  %i4116 = add nsw i32 %i4115, 1
  store i32 %i4116, ptr %i4114, align 4
  br label %bb4780

bb4120:                                           ; preds = %bb810, %bb399
  %i4121 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 42, ptr %i4121, align 8
  br label %bb4122

bb4122:                                           ; preds = %bb4186, %bb4120
  %i4123 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4124 = load i32, ptr %i4123, align 4
  %i4125 = icmp sge i32 %i4124, 8
  br i1 %i4125, label %bb4126, label %bb4138

bb4126:                                           ; preds = %bb4122
  %i4127 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4128 = load i32, ptr %i4127, align 8
  %i4129 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4130 = load i32, ptr %i4129, align 4
  %i4131 = sub nsw i32 %i4130, 8
  %i4132 = lshr i32 %i4128, %i4131
  %i4133 = and i32 %i4132, 255
  %i4134 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4135 = load i32, ptr %i4134, align 4
  %i4136 = sub nsw i32 %i4135, 8
  store i32 %i4136, ptr %i4134, align 4
  %i4137 = trunc i32 %i4133 to i8
  %i4188 = zext i8 %i4137 to i32
  %i4189 = icmp ne i32 %i4188, 114
  br i1 %i4189, label %bb4780, label %bb4192

bb4138:                                           ; preds = %bb4122
  %i4139 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4140 = load ptr, ptr %i4139, align 8
  %i4141 = getelementptr inbounds %struct.bz_stream, ptr %i4140, i32 0, i32 1
  %i4142 = load i32, ptr %i4141, align 8
  %i4143 = icmp eq i32 %i4142, 0
  br i1 %i4143, label %bb4780, label %bb4145

bb4145:                                           ; preds = %bb4138
  %i4146 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4147 = load i32, ptr %i4146, align 8
  %i4148 = shl i32 %i4147, 8
  %i4149 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4150 = load ptr, ptr %i4149, align 8
  %i4151 = getelementptr inbounds %struct.bz_stream, ptr %i4150, i32 0, i32 0
  %i4152 = load ptr, ptr %i4151, align 8
  %i4153 = load i8, ptr %i4152, align 1
  %i4154 = zext i8 %i4153 to i32
  %i4155 = or i32 %i4148, %i4154
  %i4156 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i4155, ptr %i4156, align 8
  %i4157 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4158 = load i32, ptr %i4157, align 4
  %i4159 = add nsw i32 %i4158, 8
  store i32 %i4159, ptr %i4157, align 4
  %i4160 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4161 = load ptr, ptr %i4160, align 8
  %i4162 = getelementptr inbounds %struct.bz_stream, ptr %i4161, i32 0, i32 0
  %i4163 = load ptr, ptr %i4162, align 8
  %i4164 = getelementptr inbounds i8, ptr %i4163, i32 1
  store ptr %i4164, ptr %i4162, align 8
  %i4165 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4166 = load ptr, ptr %i4165, align 8
  %i4167 = getelementptr inbounds %struct.bz_stream, ptr %i4166, i32 0, i32 1
  %i4168 = load i32, ptr %i4167, align 8
  %i4169 = add i32 %i4168, -1
  store i32 %i4169, ptr %i4167, align 8
  %i4170 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4171 = load ptr, ptr %i4170, align 8
  %i4172 = getelementptr inbounds %struct.bz_stream, ptr %i4171, i32 0, i32 2
  %i4173 = load i32, ptr %i4172, align 4
  %i4174 = add i32 %i4173, 1
  store i32 %i4174, ptr %i4172, align 4
  %i4175 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4176 = load ptr, ptr %i4175, align 8
  %i4177 = getelementptr inbounds %struct.bz_stream, ptr %i4176, i32 0, i32 2
  %i4178 = load i32, ptr %i4177, align 4
  %i4179 = icmp eq i32 %i4178, 0
  br i1 %i4179, label %bb4180, label %bb4186

bb4180:                                           ; preds = %bb4145
  %i4181 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4182 = load ptr, ptr %i4181, align 8
  %i4183 = getelementptr inbounds %struct.bz_stream, ptr %i4182, i32 0, i32 3
  %i4184 = load i32, ptr %i4183, align 8
  %i4185 = add i32 %i4184, 1
  store i32 %i4185, ptr %i4183, align 8
  br label %bb4186

bb4186:                                           ; preds = %bb4180, %bb4145
  br label %bb4122

bb4192:                                           ; preds = %bb4126, %bb399
  %i4193 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 43, ptr %i4193, align 8
  br label %bb4194

bb4194:                                           ; preds = %bb4258, %bb4192
  %i4195 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4196 = load i32, ptr %i4195, align 4
  %i4197 = icmp sge i32 %i4196, 8
  br i1 %i4197, label %bb4198, label %bb4210

bb4198:                                           ; preds = %bb4194
  %i4199 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4200 = load i32, ptr %i4199, align 8
  %i4201 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4202 = load i32, ptr %i4201, align 4
  %i4203 = sub nsw i32 %i4202, 8
  %i4204 = lshr i32 %i4200, %i4203
  %i4205 = and i32 %i4204, 255
  %i4206 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4207 = load i32, ptr %i4206, align 4
  %i4208 = sub nsw i32 %i4207, 8
  store i32 %i4208, ptr %i4206, align 4
  %i4209 = trunc i32 %i4205 to i8
  %i4260 = zext i8 %i4209 to i32
  %i4261 = icmp ne i32 %i4260, 69
  br i1 %i4261, label %bb4780, label %bb4264

bb4210:                                           ; preds = %bb4194
  %i4211 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4212 = load ptr, ptr %i4211, align 8
  %i4213 = getelementptr inbounds %struct.bz_stream, ptr %i4212, i32 0, i32 1
  %i4214 = load i32, ptr %i4213, align 8
  %i4215 = icmp eq i32 %i4214, 0
  br i1 %i4215, label %bb4780, label %bb4217

bb4217:                                           ; preds = %bb4210
  %i4218 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4219 = load i32, ptr %i4218, align 8
  %i4220 = shl i32 %i4219, 8
  %i4221 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4222 = load ptr, ptr %i4221, align 8
  %i4223 = getelementptr inbounds %struct.bz_stream, ptr %i4222, i32 0, i32 0
  %i4224 = load ptr, ptr %i4223, align 8
  %i4225 = load i8, ptr %i4224, align 1
  %i4226 = zext i8 %i4225 to i32
  %i4227 = or i32 %i4220, %i4226
  %i4228 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i4227, ptr %i4228, align 8
  %i4229 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4230 = load i32, ptr %i4229, align 4
  %i4231 = add nsw i32 %i4230, 8
  store i32 %i4231, ptr %i4229, align 4
  %i4232 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4233 = load ptr, ptr %i4232, align 8
  %i4234 = getelementptr inbounds %struct.bz_stream, ptr %i4233, i32 0, i32 0
  %i4235 = load ptr, ptr %i4234, align 8
  %i4236 = getelementptr inbounds i8, ptr %i4235, i32 1
  store ptr %i4236, ptr %i4234, align 8
  %i4237 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4238 = load ptr, ptr %i4237, align 8
  %i4239 = getelementptr inbounds %struct.bz_stream, ptr %i4238, i32 0, i32 1
  %i4240 = load i32, ptr %i4239, align 8
  %i4241 = add i32 %i4240, -1
  store i32 %i4241, ptr %i4239, align 8
  %i4242 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4243 = load ptr, ptr %i4242, align 8
  %i4244 = getelementptr inbounds %struct.bz_stream, ptr %i4243, i32 0, i32 2
  %i4245 = load i32, ptr %i4244, align 4
  %i4246 = add i32 %i4245, 1
  store i32 %i4246, ptr %i4244, align 4
  %i4247 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4248 = load ptr, ptr %i4247, align 8
  %i4249 = getelementptr inbounds %struct.bz_stream, ptr %i4248, i32 0, i32 2
  %i4250 = load i32, ptr %i4249, align 4
  %i4251 = icmp eq i32 %i4250, 0
  br i1 %i4251, label %bb4252, label %bb4258

bb4252:                                           ; preds = %bb4217
  %i4253 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4254 = load ptr, ptr %i4253, align 8
  %i4255 = getelementptr inbounds %struct.bz_stream, ptr %i4254, i32 0, i32 3
  %i4256 = load i32, ptr %i4255, align 8
  %i4257 = add i32 %i4256, 1
  store i32 %i4257, ptr %i4255, align 8
  br label %bb4258

bb4258:                                           ; preds = %bb4252, %bb4217
  br label %bb4194

bb4264:                                           ; preds = %bb4198, %bb399
  %i4265 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 44, ptr %i4265, align 8
  br label %bb4266

bb4266:                                           ; preds = %bb4330, %bb4264
  %i4267 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4268 = load i32, ptr %i4267, align 4
  %i4269 = icmp sge i32 %i4268, 8
  br i1 %i4269, label %bb4270, label %bb4282

bb4270:                                           ; preds = %bb4266
  %i4271 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4272 = load i32, ptr %i4271, align 8
  %i4273 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4274 = load i32, ptr %i4273, align 4
  %i4275 = sub nsw i32 %i4274, 8
  %i4276 = lshr i32 %i4272, %i4275
  %i4277 = and i32 %i4276, 255
  %i4278 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4279 = load i32, ptr %i4278, align 4
  %i4280 = sub nsw i32 %i4279, 8
  store i32 %i4280, ptr %i4278, align 4
  %i4281 = trunc i32 %i4277 to i8
  %i4332 = zext i8 %i4281 to i32
  %i4333 = icmp ne i32 %i4332, 56
  br i1 %i4333, label %bb4780, label %bb4336

bb4282:                                           ; preds = %bb4266
  %i4283 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4284 = load ptr, ptr %i4283, align 8
  %i4285 = getelementptr inbounds %struct.bz_stream, ptr %i4284, i32 0, i32 1
  %i4286 = load i32, ptr %i4285, align 8
  %i4287 = icmp eq i32 %i4286, 0
  br i1 %i4287, label %bb4780, label %bb4289

bb4289:                                           ; preds = %bb4282
  %i4290 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4291 = load i32, ptr %i4290, align 8
  %i4292 = shl i32 %i4291, 8
  %i4293 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4294 = load ptr, ptr %i4293, align 8
  %i4295 = getelementptr inbounds %struct.bz_stream, ptr %i4294, i32 0, i32 0
  %i4296 = load ptr, ptr %i4295, align 8
  %i4297 = load i8, ptr %i4296, align 1
  %i4298 = zext i8 %i4297 to i32
  %i4299 = or i32 %i4292, %i4298
  %i4300 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i4299, ptr %i4300, align 8
  %i4301 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4302 = load i32, ptr %i4301, align 4
  %i4303 = add nsw i32 %i4302, 8
  store i32 %i4303, ptr %i4301, align 4
  %i4304 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4305 = load ptr, ptr %i4304, align 8
  %i4306 = getelementptr inbounds %struct.bz_stream, ptr %i4305, i32 0, i32 0
  %i4307 = load ptr, ptr %i4306, align 8
  %i4308 = getelementptr inbounds i8, ptr %i4307, i32 1
  store ptr %i4308, ptr %i4306, align 8
  %i4309 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4310 = load ptr, ptr %i4309, align 8
  %i4311 = getelementptr inbounds %struct.bz_stream, ptr %i4310, i32 0, i32 1
  %i4312 = load i32, ptr %i4311, align 8
  %i4313 = add i32 %i4312, -1
  store i32 %i4313, ptr %i4311, align 8
  %i4314 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4315 = load ptr, ptr %i4314, align 8
  %i4316 = getelementptr inbounds %struct.bz_stream, ptr %i4315, i32 0, i32 2
  %i4317 = load i32, ptr %i4316, align 4
  %i4318 = add i32 %i4317, 1
  store i32 %i4318, ptr %i4316, align 4
  %i4319 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4320 = load ptr, ptr %i4319, align 8
  %i4321 = getelementptr inbounds %struct.bz_stream, ptr %i4320, i32 0, i32 2
  %i4322 = load i32, ptr %i4321, align 4
  %i4323 = icmp eq i32 %i4322, 0
  br i1 %i4323, label %bb4324, label %bb4330

bb4324:                                           ; preds = %bb4289
  %i4325 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4326 = load ptr, ptr %i4325, align 8
  %i4327 = getelementptr inbounds %struct.bz_stream, ptr %i4326, i32 0, i32 3
  %i4328 = load i32, ptr %i4327, align 8
  %i4329 = add i32 %i4328, 1
  store i32 %i4329, ptr %i4327, align 8
  br label %bb4330

bb4330:                                           ; preds = %bb4324, %bb4289
  br label %bb4266

bb4336:                                           ; preds = %bb4270, %bb399
  %i4337 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 45, ptr %i4337, align 8
  br label %bb4338

bb4338:                                           ; preds = %bb4402, %bb4336
  %i4339 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4340 = load i32, ptr %i4339, align 4
  %i4341 = icmp sge i32 %i4340, 8
  br i1 %i4341, label %bb4342, label %bb4354

bb4342:                                           ; preds = %bb4338
  %i4343 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4344 = load i32, ptr %i4343, align 8
  %i4345 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4346 = load i32, ptr %i4345, align 4
  %i4347 = sub nsw i32 %i4346, 8
  %i4348 = lshr i32 %i4344, %i4347
  %i4349 = and i32 %i4348, 255
  %i4350 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4351 = load i32, ptr %i4350, align 4
  %i4352 = sub nsw i32 %i4351, 8
  store i32 %i4352, ptr %i4350, align 4
  %i4353 = trunc i32 %i4349 to i8
  %i4404 = zext i8 %i4353 to i32
  %i4405 = icmp ne i32 %i4404, 80
  br i1 %i4405, label %bb4780, label %bb4408

bb4354:                                           ; preds = %bb4338
  %i4355 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4356 = load ptr, ptr %i4355, align 8
  %i4357 = getelementptr inbounds %struct.bz_stream, ptr %i4356, i32 0, i32 1
  %i4358 = load i32, ptr %i4357, align 8
  %i4359 = icmp eq i32 %i4358, 0
  br i1 %i4359, label %bb4780, label %bb4361

bb4361:                                           ; preds = %bb4354
  %i4362 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4363 = load i32, ptr %i4362, align 8
  %i4364 = shl i32 %i4363, 8
  %i4365 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4366 = load ptr, ptr %i4365, align 8
  %i4367 = getelementptr inbounds %struct.bz_stream, ptr %i4366, i32 0, i32 0
  %i4368 = load ptr, ptr %i4367, align 8
  %i4369 = load i8, ptr %i4368, align 1
  %i4370 = zext i8 %i4369 to i32
  %i4371 = or i32 %i4364, %i4370
  %i4372 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i4371, ptr %i4372, align 8
  %i4373 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4374 = load i32, ptr %i4373, align 4
  %i4375 = add nsw i32 %i4374, 8
  store i32 %i4375, ptr %i4373, align 4
  %i4376 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4377 = load ptr, ptr %i4376, align 8
  %i4378 = getelementptr inbounds %struct.bz_stream, ptr %i4377, i32 0, i32 0
  %i4379 = load ptr, ptr %i4378, align 8
  %i4380 = getelementptr inbounds i8, ptr %i4379, i32 1
  store ptr %i4380, ptr %i4378, align 8
  %i4381 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4382 = load ptr, ptr %i4381, align 8
  %i4383 = getelementptr inbounds %struct.bz_stream, ptr %i4382, i32 0, i32 1
  %i4384 = load i32, ptr %i4383, align 8
  %i4385 = add i32 %i4384, -1
  store i32 %i4385, ptr %i4383, align 8
  %i4386 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4387 = load ptr, ptr %i4386, align 8
  %i4388 = getelementptr inbounds %struct.bz_stream, ptr %i4387, i32 0, i32 2
  %i4389 = load i32, ptr %i4388, align 4
  %i4390 = add i32 %i4389, 1
  store i32 %i4390, ptr %i4388, align 4
  %i4391 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4392 = load ptr, ptr %i4391, align 8
  %i4393 = getelementptr inbounds %struct.bz_stream, ptr %i4392, i32 0, i32 2
  %i4394 = load i32, ptr %i4393, align 4
  %i4395 = icmp eq i32 %i4394, 0
  br i1 %i4395, label %bb4396, label %bb4402

bb4396:                                           ; preds = %bb4361
  %i4397 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4398 = load ptr, ptr %i4397, align 8
  %i4399 = getelementptr inbounds %struct.bz_stream, ptr %i4398, i32 0, i32 3
  %i4400 = load i32, ptr %i4399, align 8
  %i4401 = add i32 %i4400, 1
  store i32 %i4401, ptr %i4399, align 8
  br label %bb4402

bb4402:                                           ; preds = %bb4396, %bb4361
  br label %bb4338

bb4408:                                           ; preds = %bb4342, %bb399
  %i4409 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 46, ptr %i4409, align 8
  br label %bb4410

bb4410:                                           ; preds = %bb4474, %bb4408
  %i4411 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4412 = load i32, ptr %i4411, align 4
  %i4413 = icmp sge i32 %i4412, 8
  br i1 %i4413, label %bb4414, label %bb4426

bb4414:                                           ; preds = %bb4410
  %i4415 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4416 = load i32, ptr %i4415, align 8
  %i4417 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4418 = load i32, ptr %i4417, align 4
  %i4419 = sub nsw i32 %i4418, 8
  %i4420 = lshr i32 %i4416, %i4419
  %i4421 = and i32 %i4420, 255
  %i4422 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4423 = load i32, ptr %i4422, align 4
  %i4424 = sub nsw i32 %i4423, 8
  store i32 %i4424, ptr %i4422, align 4
  %i4425 = trunc i32 %i4421 to i8
  %i4476 = zext i8 %i4425 to i32
  %i4477 = icmp ne i32 %i4476, 144
  br i1 %i4477, label %bb4780, label %bb4479

bb4426:                                           ; preds = %bb4410
  %i4427 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4428 = load ptr, ptr %i4427, align 8
  %i4429 = getelementptr inbounds %struct.bz_stream, ptr %i4428, i32 0, i32 1
  %i4430 = load i32, ptr %i4429, align 8
  %i4431 = icmp eq i32 %i4430, 0
  br i1 %i4431, label %bb4780, label %bb4433

bb4433:                                           ; preds = %bb4426
  %i4434 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4435 = load i32, ptr %i4434, align 8
  %i4436 = shl i32 %i4435, 8
  %i4437 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4438 = load ptr, ptr %i4437, align 8
  %i4439 = getelementptr inbounds %struct.bz_stream, ptr %i4438, i32 0, i32 0
  %i4440 = load ptr, ptr %i4439, align 8
  %i4441 = load i8, ptr %i4440, align 1
  %i4442 = zext i8 %i4441 to i32
  %i4443 = or i32 %i4436, %i4442
  %i4444 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i4443, ptr %i4444, align 8
  %i4445 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4446 = load i32, ptr %i4445, align 4
  %i4447 = add nsw i32 %i4446, 8
  store i32 %i4447, ptr %i4445, align 4
  %i4448 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4449 = load ptr, ptr %i4448, align 8
  %i4450 = getelementptr inbounds %struct.bz_stream, ptr %i4449, i32 0, i32 0
  %i4451 = load ptr, ptr %i4450, align 8
  %i4452 = getelementptr inbounds i8, ptr %i4451, i32 1
  store ptr %i4452, ptr %i4450, align 8
  %i4453 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4454 = load ptr, ptr %i4453, align 8
  %i4455 = getelementptr inbounds %struct.bz_stream, ptr %i4454, i32 0, i32 1
  %i4456 = load i32, ptr %i4455, align 8
  %i4457 = add i32 %i4456, -1
  store i32 %i4457, ptr %i4455, align 8
  %i4458 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4459 = load ptr, ptr %i4458, align 8
  %i4460 = getelementptr inbounds %struct.bz_stream, ptr %i4459, i32 0, i32 2
  %i4461 = load i32, ptr %i4460, align 4
  %i4462 = add i32 %i4461, 1
  store i32 %i4462, ptr %i4460, align 4
  %i4463 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4464 = load ptr, ptr %i4463, align 8
  %i4465 = getelementptr inbounds %struct.bz_stream, ptr %i4464, i32 0, i32 2
  %i4466 = load i32, ptr %i4465, align 4
  %i4467 = icmp eq i32 %i4466, 0
  br i1 %i4467, label %bb4468, label %bb4474

bb4468:                                           ; preds = %bb4433
  %i4469 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4470 = load ptr, ptr %i4469, align 8
  %i4471 = getelementptr inbounds %struct.bz_stream, ptr %i4470, i32 0, i32 3
  %i4472 = load i32, ptr %i4471, align 8
  %i4473 = add i32 %i4472, 1
  store i32 %i4473, ptr %i4471, align 8
  br label %bb4474

bb4474:                                           ; preds = %bb4468, %bb4433
  br label %bb4410

bb4479:                                           ; preds = %bb4414
  %i4480 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 24
  store i32 0, ptr %i4480, align 4
  br label %bb4481

bb4481:                                           ; preds = %bb4479, %bb399
  %i4482 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 47, ptr %i4482, align 8
  br label %bb4483

bb4483:                                           ; preds = %bb4547, %bb4481
  %i4484 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4485 = load i32, ptr %i4484, align 4
  %i4486 = icmp sge i32 %i4485, 8
  br i1 %i4486, label %bb4487, label %bb4499

bb4487:                                           ; preds = %bb4483
  %i4488 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4489 = load i32, ptr %i4488, align 8
  %i4490 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4491 = load i32, ptr %i4490, align 4
  %i4492 = sub nsw i32 %i4491, 8
  %i4493 = lshr i32 %i4489, %i4492
  %i4494 = and i32 %i4493, 255
  %i4495 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4496 = load i32, ptr %i4495, align 4
  %i4497 = sub nsw i32 %i4496, 8
  store i32 %i4497, ptr %i4495, align 4
  %i4498 = trunc i32 %i4494 to i8
  %i4549 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 24
  %i4550 = load i32, ptr %i4549, align 4
  %i4551 = shl i32 %i4550, 8
  %i4552 = zext i8 %i4498 to i32
  %i4553 = or i32 %i4551, %i4552
  %i4554 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 24
  store i32 %i4553, ptr %i4554, align 4
  br label %bb4555

bb4499:                                           ; preds = %bb4483
  %i4500 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4501 = load ptr, ptr %i4500, align 8
  %i4502 = getelementptr inbounds %struct.bz_stream, ptr %i4501, i32 0, i32 1
  %i4503 = load i32, ptr %i4502, align 8
  %i4504 = icmp eq i32 %i4503, 0
  br i1 %i4504, label %bb4780, label %bb4506

bb4506:                                           ; preds = %bb4499
  %i4507 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4508 = load i32, ptr %i4507, align 8
  %i4509 = shl i32 %i4508, 8
  %i4510 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4511 = load ptr, ptr %i4510, align 8
  %i4512 = getelementptr inbounds %struct.bz_stream, ptr %i4511, i32 0, i32 0
  %i4513 = load ptr, ptr %i4512, align 8
  %i4514 = load i8, ptr %i4513, align 1
  %i4515 = zext i8 %i4514 to i32
  %i4516 = or i32 %i4509, %i4515
  %i4517 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i4516, ptr %i4517, align 8
  %i4518 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4519 = load i32, ptr %i4518, align 4
  %i4520 = add nsw i32 %i4519, 8
  store i32 %i4520, ptr %i4518, align 4
  %i4521 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4522 = load ptr, ptr %i4521, align 8
  %i4523 = getelementptr inbounds %struct.bz_stream, ptr %i4522, i32 0, i32 0
  %i4524 = load ptr, ptr %i4523, align 8
  %i4525 = getelementptr inbounds i8, ptr %i4524, i32 1
  store ptr %i4525, ptr %i4523, align 8
  %i4526 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4527 = load ptr, ptr %i4526, align 8
  %i4528 = getelementptr inbounds %struct.bz_stream, ptr %i4527, i32 0, i32 1
  %i4529 = load i32, ptr %i4528, align 8
  %i4530 = add i32 %i4529, -1
  store i32 %i4530, ptr %i4528, align 8
  %i4531 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4532 = load ptr, ptr %i4531, align 8
  %i4533 = getelementptr inbounds %struct.bz_stream, ptr %i4532, i32 0, i32 2
  %i4534 = load i32, ptr %i4533, align 4
  %i4535 = add i32 %i4534, 1
  store i32 %i4535, ptr %i4533, align 4
  %i4536 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4537 = load ptr, ptr %i4536, align 8
  %i4538 = getelementptr inbounds %struct.bz_stream, ptr %i4537, i32 0, i32 2
  %i4539 = load i32, ptr %i4538, align 4
  %i4540 = icmp eq i32 %i4539, 0
  br i1 %i4540, label %bb4541, label %bb4547

bb4541:                                           ; preds = %bb4506
  %i4542 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4543 = load ptr, ptr %i4542, align 8
  %i4544 = getelementptr inbounds %struct.bz_stream, ptr %i4543, i32 0, i32 3
  %i4545 = load i32, ptr %i4544, align 8
  %i4546 = add i32 %i4545, 1
  store i32 %i4546, ptr %i4544, align 8
  br label %bb4547

bb4547:                                           ; preds = %bb4541, %bb4506
  br label %bb4483

bb4555:                                           ; preds = %bb4487, %bb399
  %i4556 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 48, ptr %i4556, align 8
  br label %bb4557

bb4557:                                           ; preds = %bb4621, %bb4555
  %i4558 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4559 = load i32, ptr %i4558, align 4
  %i4560 = icmp sge i32 %i4559, 8
  br i1 %i4560, label %bb4561, label %bb4573

bb4561:                                           ; preds = %bb4557
  %i4562 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4563 = load i32, ptr %i4562, align 8
  %i4564 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4565 = load i32, ptr %i4564, align 4
  %i4566 = sub nsw i32 %i4565, 8
  %i4567 = lshr i32 %i4563, %i4566
  %i4568 = and i32 %i4567, 255
  %i4569 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4570 = load i32, ptr %i4569, align 4
  %i4571 = sub nsw i32 %i4570, 8
  store i32 %i4571, ptr %i4569, align 4
  %i4572 = trunc i32 %i4568 to i8
  %i4623 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 24
  %i4624 = load i32, ptr %i4623, align 4
  %i4625 = shl i32 %i4624, 8
  %i4626 = zext i8 %i4572 to i32
  %i4627 = or i32 %i4625, %i4626
  %i4628 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 24
  store i32 %i4627, ptr %i4628, align 4
  br label %bb4629

bb4573:                                           ; preds = %bb4557
  %i4574 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4575 = load ptr, ptr %i4574, align 8
  %i4576 = getelementptr inbounds %struct.bz_stream, ptr %i4575, i32 0, i32 1
  %i4577 = load i32, ptr %i4576, align 8
  %i4578 = icmp eq i32 %i4577, 0
  br i1 %i4578, label %bb4780, label %bb4580

bb4580:                                           ; preds = %bb4573
  %i4581 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4582 = load i32, ptr %i4581, align 8
  %i4583 = shl i32 %i4582, 8
  %i4584 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4585 = load ptr, ptr %i4584, align 8
  %i4586 = getelementptr inbounds %struct.bz_stream, ptr %i4585, i32 0, i32 0
  %i4587 = load ptr, ptr %i4586, align 8
  %i4588 = load i8, ptr %i4587, align 1
  %i4589 = zext i8 %i4588 to i32
  %i4590 = or i32 %i4583, %i4589
  %i4591 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i4590, ptr %i4591, align 8
  %i4592 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4593 = load i32, ptr %i4592, align 4
  %i4594 = add nsw i32 %i4593, 8
  store i32 %i4594, ptr %i4592, align 4
  %i4595 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4596 = load ptr, ptr %i4595, align 8
  %i4597 = getelementptr inbounds %struct.bz_stream, ptr %i4596, i32 0, i32 0
  %i4598 = load ptr, ptr %i4597, align 8
  %i4599 = getelementptr inbounds i8, ptr %i4598, i32 1
  store ptr %i4599, ptr %i4597, align 8
  %i4600 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4601 = load ptr, ptr %i4600, align 8
  %i4602 = getelementptr inbounds %struct.bz_stream, ptr %i4601, i32 0, i32 1
  %i4603 = load i32, ptr %i4602, align 8
  %i4604 = add i32 %i4603, -1
  store i32 %i4604, ptr %i4602, align 8
  %i4605 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4606 = load ptr, ptr %i4605, align 8
  %i4607 = getelementptr inbounds %struct.bz_stream, ptr %i4606, i32 0, i32 2
  %i4608 = load i32, ptr %i4607, align 4
  %i4609 = add i32 %i4608, 1
  store i32 %i4609, ptr %i4607, align 4
  %i4610 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4611 = load ptr, ptr %i4610, align 8
  %i4612 = getelementptr inbounds %struct.bz_stream, ptr %i4611, i32 0, i32 2
  %i4613 = load i32, ptr %i4612, align 4
  %i4614 = icmp eq i32 %i4613, 0
  br i1 %i4614, label %bb4615, label %bb4621

bb4615:                                           ; preds = %bb4580
  %i4616 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4617 = load ptr, ptr %i4616, align 8
  %i4618 = getelementptr inbounds %struct.bz_stream, ptr %i4617, i32 0, i32 3
  %i4619 = load i32, ptr %i4618, align 8
  %i4620 = add i32 %i4619, 1
  store i32 %i4620, ptr %i4618, align 8
  br label %bb4621

bb4621:                                           ; preds = %bb4615, %bb4580
  br label %bb4557

bb4629:                                           ; preds = %bb4561, %bb399
  %i4630 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 49, ptr %i4630, align 8
  br label %bb4631

bb4631:                                           ; preds = %bb4695, %bb4629
  %i4632 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4633 = load i32, ptr %i4632, align 4
  %i4634 = icmp sge i32 %i4633, 8
  br i1 %i4634, label %bb4635, label %bb4647

bb4635:                                           ; preds = %bb4631
  %i4636 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4637 = load i32, ptr %i4636, align 8
  %i4638 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4639 = load i32, ptr %i4638, align 4
  %i4640 = sub nsw i32 %i4639, 8
  %i4641 = lshr i32 %i4637, %i4640
  %i4642 = and i32 %i4641, 255
  %i4643 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4644 = load i32, ptr %i4643, align 4
  %i4645 = sub nsw i32 %i4644, 8
  store i32 %i4645, ptr %i4643, align 4
  %i4646 = trunc i32 %i4642 to i8
  %i4697 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 24
  %i4698 = load i32, ptr %i4697, align 4
  %i4699 = shl i32 %i4698, 8
  %i4700 = zext i8 %i4646 to i32
  %i4701 = or i32 %i4699, %i4700
  %i4702 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 24
  store i32 %i4701, ptr %i4702, align 4
  br label %bb4703

bb4647:                                           ; preds = %bb4631
  %i4648 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4649 = load ptr, ptr %i4648, align 8
  %i4650 = getelementptr inbounds %struct.bz_stream, ptr %i4649, i32 0, i32 1
  %i4651 = load i32, ptr %i4650, align 8
  %i4652 = icmp eq i32 %i4651, 0
  br i1 %i4652, label %bb4780, label %bb4654

bb4654:                                           ; preds = %bb4647
  %i4655 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4656 = load i32, ptr %i4655, align 8
  %i4657 = shl i32 %i4656, 8
  %i4658 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4659 = load ptr, ptr %i4658, align 8
  %i4660 = getelementptr inbounds %struct.bz_stream, ptr %i4659, i32 0, i32 0
  %i4661 = load ptr, ptr %i4660, align 8
  %i4662 = load i8, ptr %i4661, align 1
  %i4663 = zext i8 %i4662 to i32
  %i4664 = or i32 %i4657, %i4663
  %i4665 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i4664, ptr %i4665, align 8
  %i4666 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4667 = load i32, ptr %i4666, align 4
  %i4668 = add nsw i32 %i4667, 8
  store i32 %i4668, ptr %i4666, align 4
  %i4669 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4670 = load ptr, ptr %i4669, align 8
  %i4671 = getelementptr inbounds %struct.bz_stream, ptr %i4670, i32 0, i32 0
  %i4672 = load ptr, ptr %i4671, align 8
  %i4673 = getelementptr inbounds i8, ptr %i4672, i32 1
  store ptr %i4673, ptr %i4671, align 8
  %i4674 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4675 = load ptr, ptr %i4674, align 8
  %i4676 = getelementptr inbounds %struct.bz_stream, ptr %i4675, i32 0, i32 1
  %i4677 = load i32, ptr %i4676, align 8
  %i4678 = add i32 %i4677, -1
  store i32 %i4678, ptr %i4676, align 8
  %i4679 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4680 = load ptr, ptr %i4679, align 8
  %i4681 = getelementptr inbounds %struct.bz_stream, ptr %i4680, i32 0, i32 2
  %i4682 = load i32, ptr %i4681, align 4
  %i4683 = add i32 %i4682, 1
  store i32 %i4683, ptr %i4681, align 4
  %i4684 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4685 = load ptr, ptr %i4684, align 8
  %i4686 = getelementptr inbounds %struct.bz_stream, ptr %i4685, i32 0, i32 2
  %i4687 = load i32, ptr %i4686, align 4
  %i4688 = icmp eq i32 %i4687, 0
  br i1 %i4688, label %bb4689, label %bb4695

bb4689:                                           ; preds = %bb4654
  %i4690 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4691 = load ptr, ptr %i4690, align 8
  %i4692 = getelementptr inbounds %struct.bz_stream, ptr %i4691, i32 0, i32 3
  %i4693 = load i32, ptr %i4692, align 8
  %i4694 = add i32 %i4693, 1
  store i32 %i4694, ptr %i4692, align 8
  br label %bb4695

bb4695:                                           ; preds = %bb4689, %bb4654
  br label %bb4631

bb4703:                                           ; preds = %bb4635, %bb399
  %i4704 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 50, ptr %i4704, align 8
  br label %bb4705

bb4705:                                           ; preds = %bb4769, %bb4703
  %i4706 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4707 = load i32, ptr %i4706, align 4
  %i4708 = icmp sge i32 %i4707, 8
  br i1 %i4708, label %bb4709, label %bb4721

bb4709:                                           ; preds = %bb4705
  %i4710 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4711 = load i32, ptr %i4710, align 8
  %i4712 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4713 = load i32, ptr %i4712, align 4
  %i4714 = sub nsw i32 %i4713, 8
  %i4715 = lshr i32 %i4711, %i4714
  %i4716 = and i32 %i4715, 255
  %i4717 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4718 = load i32, ptr %i4717, align 4
  %i4719 = sub nsw i32 %i4718, 8
  store i32 %i4719, ptr %i4717, align 4
  %i4720 = trunc i32 %i4716 to i8
  %i4771 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 24
  %i4772 = load i32, ptr %i4771, align 4
  %i4773 = shl i32 %i4772, 8
  %i4774 = zext i8 %i4720 to i32
  %i4775 = or i32 %i4773, %i4774
  %i4776 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 24
  store i32 %i4775, ptr %i4776, align 4
  %i4777 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 1
  store i32 1, ptr %i4777, align 8
  br label %bb4780

bb4721:                                           ; preds = %bb4705
  %i4722 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4723 = load ptr, ptr %i4722, align 8
  %i4724 = getelementptr inbounds %struct.bz_stream, ptr %i4723, i32 0, i32 1
  %i4725 = load i32, ptr %i4724, align 8
  %i4726 = icmp eq i32 %i4725, 0
  br i1 %i4726, label %bb4780, label %bb4728

bb4728:                                           ; preds = %bb4721
  %i4729 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  %i4730 = load i32, ptr %i4729, align 8
  %i4731 = shl i32 %i4730, 8
  %i4732 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4733 = load ptr, ptr %i4732, align 8
  %i4734 = getelementptr inbounds %struct.bz_stream, ptr %i4733, i32 0, i32 0
  %i4735 = load ptr, ptr %i4734, align 8
  %i4736 = load i8, ptr %i4735, align 1
  %i4737 = zext i8 %i4736 to i32
  %i4738 = or i32 %i4731, %i4737
  %i4739 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 7
  store i32 %i4738, ptr %i4739, align 8
  %i4740 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 8
  %i4741 = load i32, ptr %i4740, align 4
  %i4742 = add nsw i32 %i4741, 8
  store i32 %i4742, ptr %i4740, align 4
  %i4743 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4744 = load ptr, ptr %i4743, align 8
  %i4745 = getelementptr inbounds %struct.bz_stream, ptr %i4744, i32 0, i32 0
  %i4746 = load ptr, ptr %i4745, align 8
  %i4747 = getelementptr inbounds i8, ptr %i4746, i32 1
  store ptr %i4747, ptr %i4745, align 8
  %i4748 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4749 = load ptr, ptr %i4748, align 8
  %i4750 = getelementptr inbounds %struct.bz_stream, ptr %i4749, i32 0, i32 1
  %i4751 = load i32, ptr %i4750, align 8
  %i4752 = add i32 %i4751, -1
  store i32 %i4752, ptr %i4750, align 8
  %i4753 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4754 = load ptr, ptr %i4753, align 8
  %i4755 = getelementptr inbounds %struct.bz_stream, ptr %i4754, i32 0, i32 2
  %i4756 = load i32, ptr %i4755, align 4
  %i4757 = add i32 %i4756, 1
  store i32 %i4757, ptr %i4755, align 4
  %i4758 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4759 = load ptr, ptr %i4758, align 8
  %i4760 = getelementptr inbounds %struct.bz_stream, ptr %i4759, i32 0, i32 2
  %i4761 = load i32, ptr %i4760, align 4
  %i4762 = icmp eq i32 %i4761, 0
  br i1 %i4762, label %bb4763, label %bb4769

bb4763:                                           ; preds = %bb4728
  %i4764 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 0
  %i4765 = load ptr, ptr %i4764, align 8
  %i4766 = getelementptr inbounds %struct.bz_stream, ptr %i4765, i32 0, i32 3
  %i4767 = load i32, ptr %i4766, align 8
  %i4768 = add i32 %i4767, 1
  store i32 %i4768, ptr %i4766, align 8
  br label %bb4769

bb4769:                                           ; preds = %bb4763, %bb4728
  br label %bb4705

bb4778:                                           ; preds = %bb399
  call void @BZ2_bz__AssertH__fail(i32 noundef 4001)
  call void @BZ2_bz__AssertH__fail(i32 noundef 4002)
  br label %bb4780

bb4780:                                           ; preds = %bb4721, %bb4647, %bb4573, %bb4499, %bb4414, %bb4426, %bb4342, %bb4354, %bb4270, %bb4282, %bb4198, %bb4210, %bb4126, %bb4138, %bb3946, %bb3926, %bb4096, %bb4076, %bb3647, %bb3628, %bb3634, %bb3577, %bb3583, %bb3565, %bb3569, %bb3544, %bb3550, %bb3492, %bb3464, %bb3414, %bb3367, %bb3150, %bb3137, %bb3122, %bb3071, %bb3077, %bb3019, %bb2991, %bb2941, %bb2894, %bb2877, %bb2848, %bb2854, %bb2796, %bb2768, %bb2718, %bb2671, %bb2497, %bb2425, %bb2401, %bb2348, %bb2270, %bb2217, %bb2131, %bb2142, %bb2059, %bb2070, %bb2044, %bb1979, %bb1876, %bb1845, %bb1773, %bb1785, %bb1711, %bb1637, %bb1568, %bb1493, %bb1419, %bb1345, %bb1271, %bb1174, %bb1186, %bb1102, %bb1114, %bb1030, %bb1042, %bb958, %bb970, %bb886, %bb898, %bb875, %bb822, %bb785, %bb749, %bb779, %bb672, %bb737, %bb684, %bb600, %bb612, %bb528, %bb540, %bb456, %bb468, %bb4778, %bb4709
  %.14358 = phi ptr [ %i447, %bb4778 ], [ %i447, %bb4709 ], [ %i447, %bb468 ], [ %i447, %bb456 ], [ %i447, %bb540 ], [ %i447, %bb528 ], [ %i447, %bb612 ], [ %i447, %bb600 ], [ %i447, %bb684 ], [ %i447, %bb737 ], [ %i447, %bb672 ], [ %i447, %bb779 ], [ %i447, %bb749 ], [ %i447, %bb785 ], [ %i447, %bb822 ], [ %i447, %bb875 ], [ %i447, %bb898 ], [ %i447, %bb886 ], [ %i447, %bb970 ], [ %i447, %bb958 ], [ %i447, %bb1042 ], [ %i447, %bb1030 ], [ %i447, %bb1114 ], [ %i447, %bb1102 ], [ %i447, %bb1186 ], [ %i447, %bb1174 ], [ %i447, %bb1271 ], [ %i447, %bb1345 ], [ %i447, %bb1419 ], [ %i447, %bb1493 ], [ %i447, %bb1568 ], [ %i447, %bb1637 ], [ %i447, %bb1711 ], [ %i447, %bb1785 ], [ %i447, %bb1773 ], [ %i447, %bb1845 ], [ %i447, %bb1876 ], [ %i447, %bb1979 ], [ %i447, %bb2044 ], [ %i447, %bb2070 ], [ %i447, %bb2059 ], [ %i447, %bb2142 ], [ %i447, %bb2131 ], [ %i447, %bb2217 ], [ %i447, %bb2270 ], [ %i447, %bb2348 ], [ %i447, %bb2401 ], [ %i447, %bb2425 ], [ %i447, %bb2497 ], [ %i447, %bb2671 ], [ %.1345, %bb2718 ], [ %.2346, %bb2768 ], [ %.3347, %bb2796 ], [ %.2346, %bb2854 ], [ %.2346, %bb2848 ], [ %.5349, %bb2877 ], [ %.5349, %bb2894 ], [ %.7351, %bb2941 ], [ %.8352, %bb2991 ], [ %.9353, %bb3019 ], [ %.8352, %bb3077 ], [ %.8352, %bb3071 ], [ %.8352, %bb3122 ], [ %.8352, %bb3137 ], [ %.4348, %bb3150 ], [ %.4348, %bb3367 ], [ %.11355, %bb3414 ], [ %.12356, %bb3464 ], [ %.13357, %bb3492 ], [ %.12356, %bb3550 ], [ %.12356, %bb3544 ], [ %.4348, %bb3569 ], [ %.4348, %bb3565 ], [ %.4348, %bb3583 ], [ %.4348, %bb3577 ], [ %.4348, %bb3634 ], [ %.4348, %bb3628 ], [ %.4348, %bb3647 ], [ %.4348, %bb4076 ], [ %.4348, %bb4096 ], [ %.4348, %bb3926 ], [ %.4348, %bb3946 ], [ %i447, %bb4138 ], [ %i447, %bb4126 ], [ %i447, %bb4210 ], [ %i447, %bb4198 ], [ %i447, %bb4282 ], [ %i447, %bb4270 ], [ %i447, %bb4354 ], [ %i447, %bb4342 ], [ %i447, %bb4426 ], [ %i447, %bb4414 ], [ %i447, %bb4499 ], [ %i447, %bb4573 ], [ %i447, %bb4647 ], [ %i447, %bb4721 ]
  %.14343 = phi ptr [ %i445, %bb4778 ], [ %i445, %bb4709 ], [ %i445, %bb468 ], [ %i445, %bb456 ], [ %i445, %bb540 ], [ %i445, %bb528 ], [ %i445, %bb612 ], [ %i445, %bb600 ], [ %i445, %bb684 ], [ %i445, %bb737 ], [ %i445, %bb672 ], [ %i445, %bb779 ], [ %i445, %bb749 ], [ %i445, %bb785 ], [ %i445, %bb822 ], [ %i445, %bb875 ], [ %i445, %bb898 ], [ %i445, %bb886 ], [ %i445, %bb970 ], [ %i445, %bb958 ], [ %i445, %bb1042 ], [ %i445, %bb1030 ], [ %i445, %bb1114 ], [ %i445, %bb1102 ], [ %i445, %bb1186 ], [ %i445, %bb1174 ], [ %i445, %bb1271 ], [ %i445, %bb1345 ], [ %i445, %bb1419 ], [ %i445, %bb1493 ], [ %i445, %bb1568 ], [ %i445, %bb1637 ], [ %i445, %bb1711 ], [ %i445, %bb1785 ], [ %i445, %bb1773 ], [ %i445, %bb1845 ], [ %i445, %bb1876 ], [ %i445, %bb1979 ], [ %i445, %bb2044 ], [ %i445, %bb2070 ], [ %i445, %bb2059 ], [ %i445, %bb2142 ], [ %i445, %bb2131 ], [ %i445, %bb2217 ], [ %i445, %bb2270 ], [ %i445, %bb2348 ], [ %i445, %bb2401 ], [ %i445, %bb2425 ], [ %i445, %bb2497 ], [ %i445, %bb2671 ], [ %.1330, %bb2718 ], [ %.2331, %bb2768 ], [ %.3332, %bb2796 ], [ %.2331, %bb2854 ], [ %.2331, %bb2848 ], [ %.5334, %bb2877 ], [ %.5334, %bb2894 ], [ %.7336, %bb2941 ], [ %.8337, %bb2991 ], [ %.9338, %bb3019 ], [ %.8337, %bb3077 ], [ %.8337, %bb3071 ], [ %.8337, %bb3122 ], [ %.8337, %bb3137 ], [ %.4333, %bb3150 ], [ %.4333, %bb3367 ], [ %.11340, %bb3414 ], [ %.12341, %bb3464 ], [ %.13342, %bb3492 ], [ %.12341, %bb3550 ], [ %.12341, %bb3544 ], [ %.4333, %bb3569 ], [ %.4333, %bb3565 ], [ %.4333, %bb3583 ], [ %.4333, %bb3577 ], [ %.4333, %bb3634 ], [ %.4333, %bb3628 ], [ %.4333, %bb3647 ], [ %.4333, %bb4076 ], [ %.4333, %bb4096 ], [ %.4333, %bb3926 ], [ %.4333, %bb3946 ], [ %i445, %bb4138 ], [ %i445, %bb4126 ], [ %i445, %bb4210 ], [ %i445, %bb4198 ], [ %i445, %bb4282 ], [ %i445, %bb4270 ], [ %i445, %bb4354 ], [ %i445, %bb4342 ], [ %i445, %bb4426 ], [ %i445, %bb4414 ], [ %i445, %bb4499 ], [ %i445, %bb4573 ], [ %i445, %bb4647 ], [ %i445, %bb4721 ]
  %.14328 = phi ptr [ %i443, %bb4778 ], [ %i443, %bb4709 ], [ %i443, %bb468 ], [ %i443, %bb456 ], [ %i443, %bb540 ], [ %i443, %bb528 ], [ %i443, %bb612 ], [ %i443, %bb600 ], [ %i443, %bb684 ], [ %i443, %bb737 ], [ %i443, %bb672 ], [ %i443, %bb779 ], [ %i443, %bb749 ], [ %i443, %bb785 ], [ %i443, %bb822 ], [ %i443, %bb875 ], [ %i443, %bb898 ], [ %i443, %bb886 ], [ %i443, %bb970 ], [ %i443, %bb958 ], [ %i443, %bb1042 ], [ %i443, %bb1030 ], [ %i443, %bb1114 ], [ %i443, %bb1102 ], [ %i443, %bb1186 ], [ %i443, %bb1174 ], [ %i443, %bb1271 ], [ %i443, %bb1345 ], [ %i443, %bb1419 ], [ %i443, %bb1493 ], [ %i443, %bb1568 ], [ %i443, %bb1637 ], [ %i443, %bb1711 ], [ %i443, %bb1785 ], [ %i443, %bb1773 ], [ %i443, %bb1845 ], [ %i443, %bb1876 ], [ %i443, %bb1979 ], [ %i443, %bb2044 ], [ %i443, %bb2070 ], [ %i443, %bb2059 ], [ %i443, %bb2142 ], [ %i443, %bb2131 ], [ %i443, %bb2217 ], [ %i443, %bb2270 ], [ %i443, %bb2348 ], [ %i443, %bb2401 ], [ %i443, %bb2425 ], [ %i443, %bb2497 ], [ %i443, %bb2671 ], [ %.1315, %bb2718 ], [ %.2316, %bb2768 ], [ %.3317, %bb2796 ], [ %.2316, %bb2854 ], [ %.2316, %bb2848 ], [ %.5319, %bb2877 ], [ %.5319, %bb2894 ], [ %.7321, %bb2941 ], [ %.8322, %bb2991 ], [ %.9323, %bb3019 ], [ %.8322, %bb3077 ], [ %.8322, %bb3071 ], [ %.8322, %bb3122 ], [ %.8322, %bb3137 ], [ %.4318, %bb3150 ], [ %.4318, %bb3367 ], [ %.11325, %bb3414 ], [ %.12326, %bb3464 ], [ %.13327, %bb3492 ], [ %.12326, %bb3550 ], [ %.12326, %bb3544 ], [ %.4318, %bb3569 ], [ %.4318, %bb3565 ], [ %.4318, %bb3583 ], [ %.4318, %bb3577 ], [ %.4318, %bb3634 ], [ %.4318, %bb3628 ], [ %.4318, %bb3647 ], [ %.4318, %bb4076 ], [ %.4318, %bb4096 ], [ %.4318, %bb3926 ], [ %.4318, %bb3946 ], [ %i443, %bb4138 ], [ %i443, %bb4126 ], [ %i443, %bb4210 ], [ %i443, %bb4198 ], [ %i443, %bb4282 ], [ %i443, %bb4270 ], [ %i443, %bb4354 ], [ %i443, %bb4342 ], [ %i443, %bb4426 ], [ %i443, %bb4414 ], [ %i443, %bb4499 ], [ %i443, %bb4573 ], [ %i443, %bb4647 ], [ %i443, %bb4721 ]
  %.14313 = phi i32 [ %i441, %bb4778 ], [ %i441, %bb4709 ], [ %i441, %bb468 ], [ %i441, %bb456 ], [ %i441, %bb540 ], [ %i441, %bb528 ], [ %i441, %bb612 ], [ %i441, %bb600 ], [ %i441, %bb684 ], [ %i441, %bb737 ], [ %i441, %bb672 ], [ %i441, %bb779 ], [ %i441, %bb749 ], [ %i441, %bb785 ], [ %i441, %bb822 ], [ %i441, %bb875 ], [ %i441, %bb898 ], [ %i441, %bb886 ], [ %i441, %bb970 ], [ %i441, %bb958 ], [ %i441, %bb1042 ], [ %i441, %bb1030 ], [ %i441, %bb1114 ], [ %i441, %bb1102 ], [ %i441, %bb1186 ], [ %i441, %bb1174 ], [ %i441, %bb1271 ], [ %i441, %bb1345 ], [ %i441, %bb1419 ], [ %i441, %bb1493 ], [ %i441, %bb1568 ], [ %i441, %bb1637 ], [ %i441, %bb1711 ], [ %i441, %bb1785 ], [ %i441, %bb1773 ], [ %i441, %bb1845 ], [ %i441, %bb1876 ], [ %i441, %bb1979 ], [ %i441, %bb2044 ], [ %i441, %bb2070 ], [ %i441, %bb2059 ], [ %i441, %bb2142 ], [ %i441, %bb2131 ], [ %i441, %bb2217 ], [ %i441, %bb2270 ], [ %i441, %bb2348 ], [ %i441, %bb2401 ], [ %i441, %bb2425 ], [ %i441, %bb2497 ], [ %i441, %bb2671 ], [ %.1300, %bb2718 ], [ %.2301, %bb2768 ], [ %.3302, %bb2796 ], [ %.2301, %bb2854 ], [ %.2301, %bb2848 ], [ %.5304, %bb2877 ], [ %.5304, %bb2894 ], [ %.7306, %bb2941 ], [ %.8307, %bb2991 ], [ %.9308, %bb3019 ], [ %.8307, %bb3077 ], [ %.8307, %bb3071 ], [ %.8307, %bb3122 ], [ %.8307, %bb3137 ], [ %.4303, %bb3150 ], [ %.4303, %bb3367 ], [ %.11310, %bb3414 ], [ %.12311, %bb3464 ], [ %.13312, %bb3492 ], [ %.12311, %bb3550 ], [ %.12311, %bb3544 ], [ %.4303, %bb3569 ], [ %.4303, %bb3565 ], [ %.4303, %bb3583 ], [ %.4303, %bb3577 ], [ %.4303, %bb3634 ], [ %.4303, %bb3628 ], [ %.4303, %bb3647 ], [ %.4303, %bb4076 ], [ %.4303, %bb4096 ], [ %.4303, %bb3926 ], [ %.4303, %bb3946 ], [ %i441, %bb4138 ], [ %i441, %bb4126 ], [ %i441, %bb4210 ], [ %i441, %bb4198 ], [ %i441, %bb4282 ], [ %i441, %bb4270 ], [ %i441, %bb4354 ], [ %i441, %bb4342 ], [ %i441, %bb4426 ], [ %i441, %bb4414 ], [ %i441, %bb4499 ], [ %i441, %bb4573 ], [ %i441, %bb4647 ], [ %i441, %bb4721 ]
  %.14298 = phi i32 [ %i439, %bb4778 ], [ %i439, %bb4709 ], [ %i439, %bb468 ], [ %i439, %bb456 ], [ %i439, %bb540 ], [ %i439, %bb528 ], [ %i439, %bb612 ], [ %i439, %bb600 ], [ %i439, %bb684 ], [ %i439, %bb737 ], [ %i439, %bb672 ], [ %i439, %bb779 ], [ %i439, %bb749 ], [ %i439, %bb785 ], [ %i439, %bb822 ], [ %i439, %bb875 ], [ %i439, %bb898 ], [ %i439, %bb886 ], [ %i439, %bb970 ], [ %i439, %bb958 ], [ %i439, %bb1042 ], [ %i439, %bb1030 ], [ %i439, %bb1114 ], [ %i439, %bb1102 ], [ %i439, %bb1186 ], [ %i439, %bb1174 ], [ %i439, %bb1271 ], [ %i439, %bb1345 ], [ %i439, %bb1419 ], [ %i439, %bb1493 ], [ %i439, %bb1568 ], [ %i439, %bb1637 ], [ %i439, %bb1711 ], [ %i439, %bb1785 ], [ %i439, %bb1773 ], [ %i439, %bb1845 ], [ %i439, %bb1876 ], [ %i439, %bb1979 ], [ %i439, %bb2044 ], [ %i439, %bb2070 ], [ %i439, %bb2059 ], [ %i439, %bb2142 ], [ %i439, %bb2131 ], [ %i439, %bb2217 ], [ %i439, %bb2270 ], [ %i439, %bb2348 ], [ %i439, %bb2401 ], [ %i439, %bb2425 ], [ %i439, %bb2497 ], [ %i439, %bb2671 ], [ %.1285, %bb2718 ], [ %.2286, %bb2768 ], [ %.3287, %bb2796 ], [ %.2286, %bb2854 ], [ %.2286, %bb2848 ], [ %.5289, %bb2877 ], [ %.5289, %bb2894 ], [ %.7291, %bb2941 ], [ %.8292, %bb2991 ], [ %.9293, %bb3019 ], [ %.8292, %bb3077 ], [ %.8292, %bb3071 ], [ %.8292, %bb3122 ], [ %.8292, %bb3137 ], [ %.4288, %bb3150 ], [ %.4288, %bb3367 ], [ %.11295, %bb3414 ], [ %.12296, %bb3464 ], [ %.13297, %bb3492 ], [ %.12296, %bb3550 ], [ %.12296, %bb3544 ], [ %.4288, %bb3569 ], [ %.4288, %bb3565 ], [ %.4288, %bb3583 ], [ %.4288, %bb3577 ], [ %.4288, %bb3634 ], [ %.4288, %bb3628 ], [ %.4288, %bb3647 ], [ %.4288, %bb4076 ], [ %.4288, %bb4096 ], [ %.4288, %bb3926 ], [ %.4288, %bb3946 ], [ %i439, %bb4138 ], [ %i439, %bb4126 ], [ %i439, %bb4210 ], [ %i439, %bb4198 ], [ %i439, %bb4282 ], [ %i439, %bb4270 ], [ %i439, %bb4354 ], [ %i439, %bb4342 ], [ %i439, %bb4426 ], [ %i439, %bb4414 ], [ %i439, %bb4499 ], [ %i439, %bb4573 ], [ %i439, %bb4647 ], [ %i439, %bb4721 ]
  %.10283 = phi i32 [ %i437, %bb4778 ], [ %i437, %bb4709 ], [ %i437, %bb468 ], [ %i437, %bb456 ], [ %i437, %bb540 ], [ %i437, %bb528 ], [ %i437, %bb612 ], [ %i437, %bb600 ], [ %i437, %bb684 ], [ %i437, %bb737 ], [ %i437, %bb672 ], [ %i437, %bb779 ], [ %i437, %bb749 ], [ %i437, %bb785 ], [ %i437, %bb822 ], [ %i437, %bb875 ], [ %i437, %bb898 ], [ %i437, %bb886 ], [ %i437, %bb970 ], [ %i437, %bb958 ], [ %i437, %bb1042 ], [ %i437, %bb1030 ], [ %i437, %bb1114 ], [ %i437, %bb1102 ], [ %i437, %bb1186 ], [ %i437, %bb1174 ], [ %i437, %bb1271 ], [ %i437, %bb1345 ], [ %i437, %bb1419 ], [ %i437, %bb1493 ], [ %i437, %bb1568 ], [ %i437, %bb1637 ], [ %i437, %bb1711 ], [ %i437, %bb1785 ], [ %i437, %bb1773 ], [ %i437, %bb1845 ], [ %i437, %bb1876 ], [ %i437, %bb1979 ], [ %i437, %bb2044 ], [ %i437, %bb2070 ], [ %i437, %bb2059 ], [ %i437, %bb2142 ], [ %i437, %bb2131 ], [ %i437, %bb2217 ], [ %i437, %bb2270 ], [ %i437, %bb2348 ], [ %i437, %bb2401 ], [ %i437, %bb2425 ], [ %i437, %bb2497 ], [ %i437, %bb2671 ], [ %i437, %bb2718 ], [ %.0272, %bb2768 ], [ %.1274, %bb2796 ], [ %.0272, %bb2854 ], [ %.0272, %bb2848 ], [ %.3276, %bb2877 ], [ %.3276, %bb2894 ], [ %.4277, %bb2941 ], [ %.5278, %bb2991 ], [ %.6279, %bb3019 ], [ %.5278, %bb3077 ], [ %.5278, %bb3071 ], [ %.5278, %bb3122 ], [ %.5278, %bb3137 ], [ %.2275, %bb3150 ], [ %.2275, %bb3367 ], [ %.7280, %bb3414 ], [ %.8281, %bb3464 ], [ %.9282, %bb3492 ], [ %.8281, %bb3550 ], [ %.8281, %bb3544 ], [ %.2275, %bb3569 ], [ %.2275, %bb3565 ], [ %.2275, %bb3583 ], [ %.2275, %bb3577 ], [ %.2275, %bb3634 ], [ %.2275, %bb3628 ], [ %.2275, %bb3647 ], [ %.2275, %bb4076 ], [ %.2275, %bb4096 ], [ %.2275, %bb3926 ], [ %.2275, %bb3946 ], [ %i437, %bb4138 ], [ %i437, %bb4126 ], [ %i437, %bb4210 ], [ %i437, %bb4198 ], [ %i437, %bb4282 ], [ %i437, %bb4270 ], [ %i437, %bb4354 ], [ %i437, %bb4342 ], [ %i437, %bb4426 ], [ %i437, %bb4414 ], [ %i437, %bb4499 ], [ %i437, %bb4573 ], [ %i437, %bb4647 ], [ %i437, %bb4721 ]
  %.10271 = phi i32 [ %i435, %bb4778 ], [ %i435, %bb4709 ], [ %i435, %bb468 ], [ %i435, %bb456 ], [ %i435, %bb540 ], [ %i435, %bb528 ], [ %i435, %bb612 ], [ %i435, %bb600 ], [ %i435, %bb684 ], [ %i435, %bb737 ], [ %i435, %bb672 ], [ %i435, %bb779 ], [ %i435, %bb749 ], [ %i435, %bb785 ], [ %i435, %bb822 ], [ %i435, %bb875 ], [ %i435, %bb898 ], [ %i435, %bb886 ], [ %i435, %bb970 ], [ %i435, %bb958 ], [ %i435, %bb1042 ], [ %i435, %bb1030 ], [ %i435, %bb1114 ], [ %i435, %bb1102 ], [ %i435, %bb1186 ], [ %i435, %bb1174 ], [ %i435, %bb1271 ], [ %i435, %bb1345 ], [ %i435, %bb1419 ], [ %i435, %bb1493 ], [ %i435, %bb1568 ], [ %i435, %bb1637 ], [ %i435, %bb1711 ], [ %i435, %bb1785 ], [ %i435, %bb1773 ], [ %i435, %bb1845 ], [ %i435, %bb1876 ], [ %i435, %bb1979 ], [ %i435, %bb2044 ], [ %i435, %bb2070 ], [ %i435, %bb2059 ], [ %i435, %bb2142 ], [ %i435, %bb2131 ], [ %i435, %bb2217 ], [ %i435, %bb2270 ], [ %i435, %bb2348 ], [ %i435, %bb2401 ], [ %i435, %bb2425 ], [ %i435, %bb2497 ], [ %i435, %bb2671 ], [ %i435, %bb2718 ], [ %.0261, %bb2768 ], [ %.1262, %bb2796 ], [ %.0261, %bb2854 ], [ %.0261, %bb2848 ], [ %.3264, %bb2877 ], [ %.3264, %bb2894 ], [ %.4265, %bb2941 ], [ %.5266, %bb2991 ], [ %.6267, %bb3019 ], [ %.5266, %bb3077 ], [ %.5266, %bb3071 ], [ %.5266, %bb3122 ], [ %.5266, %bb3137 ], [ %.2263, %bb3150 ], [ %.2263, %bb3367 ], [ %.7268, %bb3414 ], [ %.8269, %bb3464 ], [ %.9270, %bb3492 ], [ %.8269, %bb3550 ], [ %.8269, %bb3544 ], [ %.2263, %bb3569 ], [ %.2263, %bb3565 ], [ %.2263, %bb3583 ], [ %.2263, %bb3577 ], [ %.2263, %bb3634 ], [ %.2263, %bb3628 ], [ %.2263, %bb3647 ], [ %.2263, %bb4076 ], [ %.2263, %bb4096 ], [ %.2263, %bb3926 ], [ %.2263, %bb3946 ], [ %i435, %bb4138 ], [ %i435, %bb4126 ], [ %i435, %bb4210 ], [ %i435, %bb4198 ], [ %i435, %bb4282 ], [ %i435, %bb4270 ], [ %i435, %bb4354 ], [ %i435, %bb4342 ], [ %i435, %bb4426 ], [ %i435, %bb4414 ], [ %i435, %bb4499 ], [ %i435, %bb4573 ], [ %i435, %bb4647 ], [ %i435, %bb4721 ]
  %.11260 = phi i32 [ %i433, %bb4778 ], [ %i433, %bb4709 ], [ %i433, %bb468 ], [ %i433, %bb456 ], [ %i433, %bb540 ], [ %i433, %bb528 ], [ %i433, %bb612 ], [ %i433, %bb600 ], [ %i433, %bb684 ], [ %i433, %bb737 ], [ %i433, %bb672 ], [ %i433, %bb779 ], [ %i433, %bb749 ], [ %i433, %bb785 ], [ %i433, %bb822 ], [ %i433, %bb875 ], [ %i433, %bb898 ], [ %i433, %bb886 ], [ %i433, %bb970 ], [ %i433, %bb958 ], [ %i433, %bb1042 ], [ %i433, %bb1030 ], [ %i433, %bb1114 ], [ %i433, %bb1102 ], [ %i433, %bb1186 ], [ %i433, %bb1174 ], [ %i433, %bb1271 ], [ %i433, %bb1345 ], [ %i433, %bb1419 ], [ %i433, %bb1493 ], [ %i433, %bb1568 ], [ %i433, %bb1637 ], [ %i433, %bb1711 ], [ %i433, %bb1785 ], [ %i433, %bb1773 ], [ %i433, %bb1845 ], [ %i433, %bb1876 ], [ %i433, %bb1979 ], [ %i433, %bb2044 ], [ %i433, %bb2070 ], [ %i433, %bb2059 ], [ %i433, %bb2142 ], [ %i433, %bb2131 ], [ %i433, %bb2217 ], [ %i433, %bb2270 ], [ %i433, %bb2348 ], [ %i433, %bb2401 ], [ %i433, %bb2425 ], [ %i433, %bb2497 ], [ %i433, %bb2671 ], [ %.0249, %bb2718 ], [ %.1250, %bb2768 ], [ %.2251, %bb2796 ], [ %.1250, %bb2854 ], [ %.1250, %bb2848 ], [ %.4253, %bb2877 ], [ %.4253, %bb2894 ], [ %.5254, %bb2941 ], [ %.6255, %bb2991 ], [ %.7256, %bb3019 ], [ %.6255, %bb3077 ], [ %.6255, %bb3071 ], [ %.6255, %bb3122 ], [ %.6255, %bb3137 ], [ %.3252, %bb3150 ], [ %.3252, %bb3367 ], [ %.8257, %bb3414 ], [ %.9258, %bb3464 ], [ %.10259, %bb3492 ], [ %.9258, %bb3550 ], [ %.9258, %bb3544 ], [ %.3252, %bb3569 ], [ %.3252, %bb3565 ], [ %.3252, %bb3583 ], [ %.3252, %bb3577 ], [ %.3252, %bb3634 ], [ %.3252, %bb3628 ], [ %.3252, %bb3647 ], [ %.3252, %bb4076 ], [ %.3252, %bb4096 ], [ %.3252, %bb3926 ], [ %.3252, %bb3946 ], [ %i433, %bb4138 ], [ %i433, %bb4126 ], [ %i433, %bb4210 ], [ %i433, %bb4198 ], [ %i433, %bb4282 ], [ %i433, %bb4270 ], [ %i433, %bb4354 ], [ %i433, %bb4342 ], [ %i433, %bb4426 ], [ %i433, %bb4414 ], [ %i433, %bb4499 ], [ %i433, %bb4573 ], [ %i433, %bb4647 ], [ %i433, %bb4721 ]
  %.18247 = phi i32 [ %i429, %bb4778 ], [ %i429, %bb4709 ], [ %i429, %bb468 ], [ %i429, %bb456 ], [ %i429, %bb540 ], [ %i429, %bb528 ], [ %i429, %bb612 ], [ %i429, %bb600 ], [ %i429, %bb684 ], [ %i429, %bb737 ], [ %i429, %bb672 ], [ %i429, %bb779 ], [ %i429, %bb749 ], [ %i429, %bb785 ], [ %i429, %bb822 ], [ %i429, %bb875 ], [ %i429, %bb898 ], [ %i429, %bb886 ], [ %i429, %bb970 ], [ %i429, %bb958 ], [ %i429, %bb1042 ], [ %i429, %bb1030 ], [ %i429, %bb1114 ], [ %i429, %bb1102 ], [ %i429, %bb1186 ], [ %i429, %bb1174 ], [ %i429, %bb1271 ], [ %i429, %bb1345 ], [ %i429, %bb1419 ], [ %i429, %bb1493 ], [ %i429, %bb1568 ], [ %i429, %bb1637 ], [ %i429, %bb1711 ], [ %i429, %bb1785 ], [ %i429, %bb1773 ], [ %i429, %bb1845 ], [ %i429, %bb1876 ], [ %i429, %bb1979 ], [ %i429, %bb2044 ], [ %i429, %bb2070 ], [ %i429, %bb2059 ], [ %i429, %bb2142 ], [ %i429, %bb2131 ], [ %i429, %bb2217 ], [ %i429, %bb2270 ], [ %.1230, %bb2348 ], [ %.3232, %bb2401 ], [ %.4233, %bb2425 ], [ %.5234, %bb2497 ], [ %.0229, %bb2671 ], [ %.7236, %bb2718 ], [ %.8237, %bb2768 ], [ %.9238, %bb2796 ], [ %.8237, %bb2854 ], [ %.8237, %bb2848 ], [ %.11240, %bb2877 ], [ %.11240, %bb2894 ], [ %.12241, %bb2941 ], [ %.13242, %bb2991 ], [ %.14243, %bb3019 ], [ %.13242, %bb3077 ], [ %.13242, %bb3071 ], [ %.13242, %bb3122 ], [ %.13242, %bb3137 ], [ %.10239, %bb3150 ], [ %.10239, %bb3367 ], [ %.15244, %bb3414 ], [ %.16245, %bb3464 ], [ %.17246, %bb3492 ], [ %.16245, %bb3550 ], [ %.16245, %bb3544 ], [ %.10239, %bb3569 ], [ %.10239, %bb3565 ], [ %.10239, %bb3583 ], [ %.10239, %bb3577 ], [ %.10239, %bb3634 ], [ %.10239, %bb3628 ], [ %.10239, %bb3647 ], [ %.10239, %bb4076 ], [ %.10239, %bb4096 ], [ %.10239, %bb3926 ], [ %.10239, %bb3946 ], [ %i429, %bb4138 ], [ %i429, %bb4126 ], [ %i429, %bb4210 ], [ %i429, %bb4198 ], [ %i429, %bb4282 ], [ %i429, %bb4270 ], [ %i429, %bb4354 ], [ %i429, %bb4342 ], [ %i429, %bb4426 ], [ %i429, %bb4414 ], [ %i429, %bb4499 ], [ %i429, %bb4573 ], [ %i429, %bb4647 ], [ %i429, %bb4721 ]
  %.8228 = phi i32 [ %i427, %bb4778 ], [ %i427, %bb4709 ], [ %i427, %bb468 ], [ %i427, %bb456 ], [ %i427, %bb540 ], [ %i427, %bb528 ], [ %i427, %bb612 ], [ %i427, %bb600 ], [ %i427, %bb684 ], [ %i427, %bb737 ], [ %i427, %bb672 ], [ %i427, %bb779 ], [ %i427, %bb749 ], [ %i427, %bb785 ], [ %i427, %bb822 ], [ %i427, %bb875 ], [ %i427, %bb898 ], [ %i427, %bb886 ], [ %i427, %bb970 ], [ %i427, %bb958 ], [ %i427, %bb1042 ], [ %i427, %bb1030 ], [ %i427, %bb1114 ], [ %i427, %bb1102 ], [ %i427, %bb1186 ], [ %i427, %bb1174 ], [ %i427, %bb1271 ], [ %i427, %bb1345 ], [ %i427, %bb1419 ], [ %i427, %bb1493 ], [ %i427, %bb1568 ], [ %i427, %bb1637 ], [ %i427, %bb1711 ], [ %i427, %bb1785 ], [ %i427, %bb1773 ], [ %i427, %bb1845 ], [ %i427, %bb1876 ], [ %i427, %bb1979 ], [ %i427, %bb2044 ], [ %i427, %bb2070 ], [ %i427, %bb2059 ], [ %i427, %bb2142 ], [ %i427, %bb2131 ], [ %i427, %bb2217 ], [ %i427, %bb2270 ], [ %i427, %bb2348 ], [ %i427, %bb2401 ], [ %i427, %bb2425 ], [ %i427, %bb2497 ], [ %i427, %bb2671 ], [ %i427, %bb2718 ], [ %i427, %bb2768 ], [ %i427, %bb2796 ], [ %i427, %bb2854 ], [ %i427, %bb2848 ], [ %.1221, %bb2877 ], [ %i2892, %bb2894 ], [ %.2222, %bb2941 ], [ %.3223, %bb2991 ], [ %.4224, %bb3019 ], [ %.3223, %bb3077 ], [ %.3223, %bb3071 ], [ %.3223, %bb3122 ], [ %.3223, %bb3137 ], [ %.0220, %bb3150 ], [ %.0220, %bb3367 ], [ %.5225, %bb3414 ], [ %.6226, %bb3464 ], [ %.7227, %bb3492 ], [ %.6226, %bb3550 ], [ %.6226, %bb3544 ], [ %.0220, %bb3569 ], [ %.0220, %bb3565 ], [ %.0220, %bb3583 ], [ %.0220, %bb3577 ], [ %.0220, %bb3634 ], [ %.0220, %bb3628 ], [ %.0220, %bb3647 ], [ %.0220, %bb4076 ], [ %.0220, %bb4096 ], [ %.0220, %bb3926 ], [ %.0220, %bb3946 ], [ %i427, %bb4138 ], [ %i427, %bb4126 ], [ %i427, %bb4210 ], [ %i427, %bb4198 ], [ %i427, %bb4282 ], [ %i427, %bb4270 ], [ %i427, %bb4354 ], [ %i427, %bb4342 ], [ %i427, %bb4426 ], [ %i427, %bb4414 ], [ %i427, %bb4499 ], [ %i427, %bb4573 ], [ %i427, %bb4647 ], [ %i427, %bb4721 ]
  %.13219 = phi i32 [ %i425, %bb4778 ], [ %i425, %bb4709 ], [ %i425, %bb468 ], [ %i425, %bb456 ], [ %i425, %bb540 ], [ %i425, %bb528 ], [ %i425, %bb612 ], [ %i425, %bb600 ], [ %i425, %bb684 ], [ %i425, %bb737 ], [ %i425, %bb672 ], [ %i425, %bb779 ], [ %i425, %bb749 ], [ %i425, %bb785 ], [ %i425, %bb822 ], [ %i425, %bb875 ], [ %i425, %bb898 ], [ %i425, %bb886 ], [ %i425, %bb970 ], [ %i425, %bb958 ], [ %i425, %bb1042 ], [ %i425, %bb1030 ], [ %i425, %bb1114 ], [ %i425, %bb1102 ], [ %i425, %bb1186 ], [ %i425, %bb1174 ], [ %i425, %bb1271 ], [ %i425, %bb1345 ], [ %i425, %bb1419 ], [ %i425, %bb1493 ], [ %i425, %bb1568 ], [ %i425, %bb1637 ], [ %i425, %bb1711 ], [ %i425, %bb1785 ], [ %i425, %bb1773 ], [ %i425, %bb1845 ], [ %i425, %bb1876 ], [ %i425, %bb1979 ], [ %i425, %bb2044 ], [ %i425, %bb2070 ], [ %i425, %bb2059 ], [ %i425, %bb2142 ], [ %i425, %bb2131 ], [ %i425, %bb2217 ], [ %i425, %bb2270 ], [ %i425, %bb2348 ], [ %i425, %bb2401 ], [ %i425, %bb2425 ], [ %i425, %bb2497 ], [ %i425, %bb2671 ], [ %i425, %bb2718 ], [ %i425, %bb2768 ], [ %i425, %bb2796 ], [ %i425, %bb2854 ], [ %i425, %bb2848 ], [ %.1207, %bb2877 ], [ %.3209, %bb2894 ], [ %.4210, %bb2941 ], [ %.5211, %bb2991 ], [ %.6212, %bb3019 ], [ %.5211, %bb3077 ], [ %.5211, %bb3071 ], [ %.7213, %bb3122 ], [ %.8214, %bb3137 ], [ %.0206, %bb3150 ], [ %.0206, %bb3367 ], [ %.10216, %bb3414 ], [ %.11217, %bb3464 ], [ %.12218, %bb3492 ], [ %.11217, %bb3550 ], [ %.11217, %bb3544 ], [ %.0206, %bb3569 ], [ %.0206, %bb3565 ], [ %.0206, %bb3583 ], [ %.0206, %bb3577 ], [ %.0206, %bb3634 ], [ %.0206, %bb3628 ], [ %.0206, %bb3647 ], [ %.0206, %bb4076 ], [ %.0206, %bb4096 ], [ %.0206, %bb3926 ], [ %.0206, %bb3946 ], [ %i425, %bb4138 ], [ %i425, %bb4126 ], [ %i425, %bb4210 ], [ %i425, %bb4198 ], [ %i425, %bb4282 ], [ %i425, %bb4270 ], [ %i425, %bb4354 ], [ %i425, %bb4342 ], [ %i425, %bb4426 ], [ %i425, %bb4414 ], [ %i425, %bb4499 ], [ %i425, %bb4573 ], [ %i425, %bb4647 ], [ %i425, %bb4721 ]
  %.14205 = phi i32 [ %i423, %bb4778 ], [ %i423, %bb4709 ], [ %i423, %bb468 ], [ %i423, %bb456 ], [ %i423, %bb540 ], [ %i423, %bb528 ], [ %i423, %bb612 ], [ %i423, %bb600 ], [ %i423, %bb684 ], [ %i423, %bb737 ], [ %i423, %bb672 ], [ %i423, %bb779 ], [ %i423, %bb749 ], [ %i423, %bb785 ], [ %i423, %bb822 ], [ %i423, %bb875 ], [ %i423, %bb898 ], [ %i423, %bb886 ], [ %i423, %bb970 ], [ %i423, %bb958 ], [ %i423, %bb1042 ], [ %i423, %bb1030 ], [ %i423, %bb1114 ], [ %i423, %bb1102 ], [ %i423, %bb1186 ], [ %i423, %bb1174 ], [ %i423, %bb1271 ], [ %i423, %bb1345 ], [ %i423, %bb1419 ], [ %i423, %bb1493 ], [ %i423, %bb1568 ], [ %i423, %bb1637 ], [ %i423, %bb1711 ], [ %i423, %bb1785 ], [ %i423, %bb1773 ], [ %i423, %bb1845 ], [ %i423, %bb1876 ], [ %i423, %bb1979 ], [ %i423, %bb2044 ], [ %i423, %bb2070 ], [ %i423, %bb2059 ], [ %i423, %bb2142 ], [ %i423, %bb2131 ], [ %i423, %bb2217 ], [ %i423, %bb2270 ], [ %i423, %bb2348 ], [ %i423, %bb2401 ], [ %i423, %bb2425 ], [ %i423, %bb2497 ], [ 0, %bb2671 ], [ %.0191, %bb2718 ], [ %.1192, %bb2768 ], [ %.2193, %bb2796 ], [ %.1192, %bb2854 ], [ %.1192, %bb2848 ], [ %.4195, %bb2877 ], [ %.4195, %bb2894 ], [ %.5196, %bb2941 ], [ %.6197, %bb2991 ], [ %.7198, %bb3019 ], [ %.6197, %bb3077 ], [ %.6197, %bb3071 ], [ %.8199, %bb3122 ], [ %.9200, %bb3137 ], [ %.3194, %bb3150 ], [ %i3365, %bb3367 ], [ %.11202, %bb3414 ], [ %.12203, %bb3464 ], [ %.13204, %bb3492 ], [ %.12203, %bb3550 ], [ %.12203, %bb3544 ], [ %.3194, %bb3569 ], [ %.3194, %bb3565 ], [ %.3194, %bb3583 ], [ %.3194, %bb3577 ], [ %.3194, %bb3634 ], [ %.3194, %bb3628 ], [ %.3194, %bb3647 ], [ %.3194, %bb4076 ], [ %.3194, %bb4096 ], [ %.3194, %bb3926 ], [ %.3194, %bb3946 ], [ %i423, %bb4138 ], [ %i423, %bb4126 ], [ %i423, %bb4210 ], [ %i423, %bb4198 ], [ %i423, %bb4282 ], [ %i423, %bb4270 ], [ %i423, %bb4354 ], [ %i423, %bb4342 ], [ %i423, %bb4426 ], [ %i423, %bb4414 ], [ %i423, %bb4499 ], [ %i423, %bb4573 ], [ %i423, %bb4647 ], [ %i423, %bb4721 ]
  %.11190 = phi i32 [ %i421, %bb4778 ], [ %i421, %bb4709 ], [ %i421, %bb468 ], [ %i421, %bb456 ], [ %i421, %bb540 ], [ %i421, %bb528 ], [ %i421, %bb612 ], [ %i421, %bb600 ], [ %i421, %bb684 ], [ %i421, %bb737 ], [ %i421, %bb672 ], [ %i421, %bb779 ], [ %i421, %bb749 ], [ %i421, %bb785 ], [ %i421, %bb822 ], [ %i421, %bb875 ], [ %i421, %bb898 ], [ %i421, %bb886 ], [ %i421, %bb970 ], [ %i421, %bb958 ], [ %i421, %bb1042 ], [ %i421, %bb1030 ], [ %i421, %bb1114 ], [ %i421, %bb1102 ], [ %i421, %bb1186 ], [ %i421, %bb1174 ], [ %i421, %bb1271 ], [ %i421, %bb1345 ], [ %i421, %bb1419 ], [ %i421, %bb1493 ], [ %i421, %bb1568 ], [ %i421, %bb1637 ], [ %i421, %bb1711 ], [ %i421, %bb1785 ], [ %i421, %bb1773 ], [ %i421, %bb1845 ], [ %i421, %bb1876 ], [ %i421, %bb1979 ], [ %i421, %bb2044 ], [ %i421, %bb2070 ], [ %i421, %bb2059 ], [ %i421, %bb2142 ], [ %i421, %bb2131 ], [ %i421, %bb2217 ], [ %i421, %bb2270 ], [ %i421, %bb2348 ], [ %i421, %bb2401 ], [ %i421, %bb2425 ], [ %i421, %bb2497 ], [ %i2637, %bb2671 ], [ %.0179, %bb2718 ], [ %.1180, %bb2768 ], [ %.2181, %bb2796 ], [ %.1180, %bb2854 ], [ %.1180, %bb2848 ], [ %.4183, %bb2877 ], [ %.4183, %bb2894 ], [ %.5184, %bb2941 ], [ %.6185, %bb2991 ], [ %.7186, %bb3019 ], [ %.6185, %bb3077 ], [ %.6185, %bb3071 ], [ %.6185, %bb3122 ], [ %.6185, %bb3137 ], [ %.3182, %bb3150 ], [ %.3182, %bb3367 ], [ %.8187, %bb3414 ], [ %.9188, %bb3464 ], [ %.10189, %bb3492 ], [ %.9188, %bb3550 ], [ %.9188, %bb3544 ], [ %.3182, %bb3569 ], [ %.3182, %bb3565 ], [ %.3182, %bb3583 ], [ %.3182, %bb3577 ], [ %.3182, %bb3634 ], [ %.3182, %bb3628 ], [ %.3182, %bb3647 ], [ %.3182, %bb4076 ], [ %.3182, %bb4096 ], [ %.3182, %bb3926 ], [ %.3182, %bb3946 ], [ %i421, %bb4138 ], [ %i421, %bb4126 ], [ %i421, %bb4210 ], [ %i421, %bb4198 ], [ %i421, %bb4282 ], [ %i421, %bb4270 ], [ %i421, %bb4354 ], [ %i421, %bb4342 ], [ %i421, %bb4426 ], [ %i421, %bb4414 ], [ %i421, %bb4499 ], [ %i421, %bb4573 ], [ %i421, %bb4647 ], [ %i421, %bb4721 ]
  %.8178 = phi i32 [ %i419, %bb4778 ], [ %i419, %bb4709 ], [ %i419, %bb468 ], [ %i419, %bb456 ], [ %i419, %bb540 ], [ %i419, %bb528 ], [ %i419, %bb612 ], [ %i419, %bb600 ], [ %i419, %bb684 ], [ %i419, %bb737 ], [ %i419, %bb672 ], [ %i419, %bb779 ], [ %i419, %bb749 ], [ %i419, %bb785 ], [ %i419, %bb822 ], [ %i419, %bb875 ], [ %i419, %bb898 ], [ %i419, %bb886 ], [ %i419, %bb970 ], [ %i419, %bb958 ], [ %i419, %bb1042 ], [ %i419, %bb1030 ], [ %i419, %bb1114 ], [ %i419, %bb1102 ], [ %i419, %bb1186 ], [ %i419, %bb1174 ], [ %i419, %bb1271 ], [ %i419, %bb1345 ], [ %i419, %bb1419 ], [ %i419, %bb1493 ], [ %i419, %bb1568 ], [ %i419, %bb1637 ], [ %i419, %bb1711 ], [ %i419, %bb1785 ], [ %i419, %bb1773 ], [ %i419, %bb1845 ], [ %i419, %bb1876 ], [ %i419, %bb1979 ], [ %i419, %bb2044 ], [ %i419, %bb2070 ], [ %i419, %bb2059 ], [ %i419, %bb2142 ], [ %i419, %bb2131 ], [ %i419, %bb2217 ], [ %i419, %bb2270 ], [ %i419, %bb2348 ], [ %i419, %bb2401 ], [ %i419, %bb2425 ], [ %i419, %bb2497 ], [ %i419, %bb2671 ], [ %i419, %bb2718 ], [ %i419, %bb2768 ], [ %i419, %bb2796 ], [ %i419, %bb2854 ], [ %i419, %bb2848 ], [ %.1171, %bb2877 ], [ %.1171, %bb2894 ], [ %.2172, %bb2941 ], [ %.3173, %bb2991 ], [ %.4174, %bb3019 ], [ %.3173, %bb3077 ], [ %.3173, %bb3071 ], [ %i3091, %bb3122 ], [ %i3091, %bb3137 ], [ %.0170, %bb3150 ], [ %.0170, %bb3367 ], [ %.5175, %bb3414 ], [ %.6176, %bb3464 ], [ %.7177, %bb3492 ], [ %.6176, %bb3550 ], [ %.6176, %bb3544 ], [ %.0170, %bb3569 ], [ %.0170, %bb3565 ], [ %.0170, %bb3583 ], [ %.0170, %bb3577 ], [ %.0170, %bb3634 ], [ %.0170, %bb3628 ], [ %.0170, %bb3647 ], [ %.0170, %bb4076 ], [ %.0170, %bb4096 ], [ %.0170, %bb3926 ], [ %.0170, %bb3946 ], [ %i419, %bb4138 ], [ %i419, %bb4126 ], [ %i419, %bb4210 ], [ %i419, %bb4198 ], [ %i419, %bb4282 ], [ %i419, %bb4270 ], [ %i419, %bb4354 ], [ %i419, %bb4342 ], [ %i419, %bb4426 ], [ %i419, %bb4414 ], [ %i419, %bb4499 ], [ %i419, %bb4573 ], [ %i419, %bb4647 ], [ %i419, %bb4721 ]
  %.14169 = phi i32 [ %i417, %bb4778 ], [ %i417, %bb4709 ], [ %i417, %bb468 ], [ %i417, %bb456 ], [ %i417, %bb540 ], [ %i417, %bb528 ], [ %i417, %bb612 ], [ %i417, %bb600 ], [ %i417, %bb684 ], [ %i417, %bb737 ], [ %i417, %bb672 ], [ %i417, %bb779 ], [ %i417, %bb749 ], [ %i417, %bb785 ], [ %i417, %bb822 ], [ %i417, %bb875 ], [ %i417, %bb898 ], [ %i417, %bb886 ], [ %i417, %bb970 ], [ %i417, %bb958 ], [ %i417, %bb1042 ], [ %i417, %bb1030 ], [ %i417, %bb1114 ], [ %i417, %bb1102 ], [ %i417, %bb1186 ], [ %i417, %bb1174 ], [ %i417, %bb1271 ], [ %i417, %bb1345 ], [ %i417, %bb1419 ], [ %i417, %bb1493 ], [ %i417, %bb1568 ], [ %i417, %bb1637 ], [ %i417, %bb1711 ], [ %i417, %bb1785 ], [ %i417, %bb1773 ], [ %i417, %bb1845 ], [ %i417, %bb1876 ], [ %i417, %bb1979 ], [ %i417, %bb2044 ], [ %i417, %bb2070 ], [ %i417, %bb2059 ], [ %i417, %bb2142 ], [ %i417, %bb2131 ], [ %i417, %bb2217 ], [ %i417, %bb2270 ], [ %i417, %bb2348 ], [ %i417, %bb2401 ], [ %i417, %bb2425 ], [ %i417, %bb2497 ], [ 0, %bb2671 ], [ %.1156, %bb2718 ], [ %.2157, %bb2768 ], [ %.3158, %bb2796 ], [ %.2157, %bb2854 ], [ %.2157, %bb2848 ], [ %.5160, %bb2877 ], [ %.5160, %bb2894 ], [ %.7162, %bb2941 ], [ %.8163, %bb2991 ], [ %.9164, %bb3019 ], [ %.8163, %bb3077 ], [ %.8163, %bb3071 ], [ %.8163, %bb3122 ], [ %.8163, %bb3137 ], [ %.4159, %bb3150 ], [ %.4159, %bb3367 ], [ %.11166, %bb3414 ], [ %.12167, %bb3464 ], [ %.13168, %bb3492 ], [ %.12167, %bb3550 ], [ %.12167, %bb3544 ], [ %.4159, %bb3569 ], [ %.4159, %bb3565 ], [ %.4159, %bb3583 ], [ %.4159, %bb3577 ], [ %.4159, %bb3634 ], [ %.4159, %bb3628 ], [ %.4159, %bb3647 ], [ %.4159, %bb4076 ], [ %.4159, %bb4096 ], [ %.4159, %bb3926 ], [ %.4159, %bb3946 ], [ %i417, %bb4138 ], [ %i417, %bb4126 ], [ %i417, %bb4210 ], [ %i417, %bb4198 ], [ %i417, %bb4282 ], [ %i417, %bb4270 ], [ %i417, %bb4354 ], [ %i417, %bb4342 ], [ %i417, %bb4426 ], [ %i417, %bb4414 ], [ %i417, %bb4499 ], [ %i417, %bb4573 ], [ %i417, %bb4647 ], [ %i417, %bb4721 ]
  %.14154 = phi i32 [ %i415, %bb4778 ], [ %i415, %bb4709 ], [ %i415, %bb468 ], [ %i415, %bb456 ], [ %i415, %bb540 ], [ %i415, %bb528 ], [ %i415, %bb612 ], [ %i415, %bb600 ], [ %i415, %bb684 ], [ %i415, %bb737 ], [ %i415, %bb672 ], [ %i415, %bb779 ], [ %i415, %bb749 ], [ %i415, %bb785 ], [ %i415, %bb822 ], [ %i415, %bb875 ], [ %i415, %bb898 ], [ %i415, %bb886 ], [ %i415, %bb970 ], [ %i415, %bb958 ], [ %i415, %bb1042 ], [ %i415, %bb1030 ], [ %i415, %bb1114 ], [ %i415, %bb1102 ], [ %i415, %bb1186 ], [ %i415, %bb1174 ], [ %i415, %bb1271 ], [ %i415, %bb1345 ], [ %i415, %bb1419 ], [ %i415, %bb1493 ], [ %i415, %bb1568 ], [ %i415, %bb1637 ], [ %i415, %bb1711 ], [ %i415, %bb1785 ], [ %i415, %bb1773 ], [ %i415, %bb1845 ], [ %i415, %bb1876 ], [ %i415, %bb1979 ], [ %i415, %bb2044 ], [ %i415, %bb2070 ], [ %i415, %bb2059 ], [ %i415, %bb2142 ], [ %i415, %bb2131 ], [ %i415, %bb2217 ], [ %i415, %bb2270 ], [ %i415, %bb2348 ], [ %i415, %bb2401 ], [ %i415, %bb2425 ], [ %i415, %bb2497 ], [ %i2672, %bb2671 ], [ %.1141, %bb2718 ], [ %.2142, %bb2768 ], [ %.3143, %bb2796 ], [ %.2142, %bb2854 ], [ %.2142, %bb2848 ], [ %.5145, %bb2877 ], [ %i2895, %bb2894 ], [ %.7147, %bb2941 ], [ %.8148, %bb2991 ], [ %.9149, %bb3019 ], [ %.8148, %bb3077 ], [ %.8148, %bb3071 ], [ %.8148, %bb3122 ], [ %.8148, %bb3137 ], [ %.4144, %bb3150 ], [ %i3368, %bb3367 ], [ %.11151, %bb3414 ], [ %.12152, %bb3464 ], [ %.13153, %bb3492 ], [ %.12152, %bb3550 ], [ %.12152, %bb3544 ], [ %.4144, %bb3569 ], [ %.4144, %bb3565 ], [ %.4144, %bb3583 ], [ %.4144, %bb3577 ], [ %.4144, %bb3634 ], [ %.4144, %bb3628 ], [ %.4144, %bb3647 ], [ %.4144, %bb4076 ], [ %.4144, %bb4096 ], [ %.4144, %bb3926 ], [ %.4144, %bb3946 ], [ %i415, %bb4138 ], [ %i415, %bb4126 ], [ %i415, %bb4210 ], [ %i415, %bb4198 ], [ %i415, %bb4282 ], [ %i415, %bb4270 ], [ %i415, %bb4354 ], [ %i415, %bb4342 ], [ %i415, %bb4426 ], [ %i415, %bb4414 ], [ %i415, %bb4499 ], [ %i415, %bb4573 ], [ %i415, %bb4647 ], [ %i415, %bb4721 ]
  %.11139 = phi i32 [ %i413, %bb4778 ], [ %i413, %bb4709 ], [ %i413, %bb468 ], [ %i413, %bb456 ], [ %i413, %bb540 ], [ %i413, %bb528 ], [ %i413, %bb612 ], [ %i413, %bb600 ], [ %i413, %bb684 ], [ %i413, %bb737 ], [ %i413, %bb672 ], [ %i413, %bb779 ], [ %i413, %bb749 ], [ %i413, %bb785 ], [ %i413, %bb822 ], [ %i413, %bb875 ], [ %i413, %bb898 ], [ %i413, %bb886 ], [ %i413, %bb970 ], [ %i413, %bb958 ], [ %i413, %bb1042 ], [ %i413, %bb1030 ], [ %i413, %bb1114 ], [ %i413, %bb1102 ], [ %i413, %bb1186 ], [ %i413, %bb1174 ], [ %i413, %bb1271 ], [ %i413, %bb1345 ], [ %i413, %bb1419 ], [ %i413, %bb1493 ], [ %i413, %bb1568 ], [ %i413, %bb1637 ], [ %i413, %bb1711 ], [ %i413, %bb1785 ], [ %i413, %bb1773 ], [ %i413, %bb1845 ], [ %i413, %bb1876 ], [ %i413, %bb1979 ], [ %i413, %bb2044 ], [ %i413, %bb2070 ], [ %i413, %bb2059 ], [ %i413, %bb2142 ], [ %i413, %bb2131 ], [ %i413, %bb2217 ], [ %i413, %bb2270 ], [ %i413, %bb2348 ], [ %i413, %bb2401 ], [ %i413, %bb2425 ], [ %i413, %bb2497 ], [ %i2634, %bb2671 ], [ %.0128, %bb2718 ], [ %.1129, %bb2768 ], [ %.2130, %bb2796 ], [ %.1129, %bb2854 ], [ %.1129, %bb2848 ], [ %.4132, %bb2877 ], [ %.4132, %bb2894 ], [ %.5133, %bb2941 ], [ %.6134, %bb2991 ], [ %.7135, %bb3019 ], [ %.6134, %bb3077 ], [ %.6134, %bb3071 ], [ %.6134, %bb3122 ], [ %.6134, %bb3137 ], [ %.3131, %bb3150 ], [ %.3131, %bb3367 ], [ %.8136, %bb3414 ], [ %.9137, %bb3464 ], [ %.10138, %bb3492 ], [ %.9137, %bb3550 ], [ %.9137, %bb3544 ], [ %.3131, %bb3569 ], [ %.3131, %bb3565 ], [ %.3131, %bb3583 ], [ %.3131, %bb3577 ], [ %.3131, %bb3634 ], [ %.3131, %bb3628 ], [ %.3131, %bb3647 ], [ %.3131, %bb4076 ], [ %.3131, %bb4096 ], [ %.3131, %bb3926 ], [ %.3131, %bb3946 ], [ %i413, %bb4138 ], [ %i413, %bb4126 ], [ %i413, %bb4210 ], [ %i413, %bb4198 ], [ %i413, %bb4282 ], [ %i413, %bb4270 ], [ %i413, %bb4354 ], [ %i413, %bb4342 ], [ %i413, %bb4426 ], [ %i413, %bb4414 ], [ %i413, %bb4499 ], [ %i413, %bb4573 ], [ %i413, %bb4647 ], [ %i413, %bb4721 ]
  %.21127 = phi i32 [ %i411, %bb4778 ], [ %i411, %bb4709 ], [ %i411, %bb468 ], [ %i411, %bb456 ], [ %i411, %bb540 ], [ %i411, %bb528 ], [ %i411, %bb612 ], [ %i411, %bb600 ], [ %i411, %bb684 ], [ %i411, %bb737 ], [ %i411, %bb672 ], [ %i411, %bb779 ], [ %i411, %bb749 ], [ %i411, %bb785 ], [ %i411, %bb822 ], [ %i411, %bb875 ], [ %i411, %bb898 ], [ %i411, %bb886 ], [ %i411, %bb970 ], [ %i411, %bb958 ], [ %i411, %bb1042 ], [ %i411, %bb1030 ], [ %i411, %bb1114 ], [ %i411, %bb1102 ], [ %i411, %bb1186 ], [ %i411, %bb1174 ], [ %i411, %bb1271 ], [ %i411, %bb1345 ], [ %i411, %bb1419 ], [ %i411, %bb1493 ], [ %i411, %bb1568 ], [ %i411, %bb1637 ], [ %i411, %bb1711 ], [ %i411, %bb1785 ], [ %i411, %bb1773 ], [ %i411, %bb1845 ], [ %i411, %bb1876 ], [ %i411, %bb1979 ], [ %i411, %bb2044 ], [ %i411, %bb2070 ], [ %i411, %bb2059 ], [ %i411, %bb2142 ], [ %i2138, %bb2131 ], [ %.2108, %bb2217 ], [ %.2108, %bb2270 ], [ %.5111, %bb2348 ], [ %.7113, %bb2401 ], [ %.8114, %bb2425 ], [ %.9115, %bb2497 ], [ %.4110, %bb2671 ], [ %.10116, %bb2718 ], [ %.11117, %bb2768 ], [ %.12118, %bb2796 ], [ %.11117, %bb2854 ], [ %.11117, %bb2848 ], [ %.14120, %bb2877 ], [ %.14120, %bb2894 ], [ %.15121, %bb2941 ], [ %.16122, %bb2991 ], [ %.17123, %bb3019 ], [ %.16122, %bb3077 ], [ %.16122, %bb3071 ], [ %.16122, %bb3122 ], [ %.16122, %bb3137 ], [ %.13119, %bb3150 ], [ %.13119, %bb3367 ], [ %.18124, %bb3414 ], [ %.19125, %bb3464 ], [ %.20126, %bb3492 ], [ %.19125, %bb3550 ], [ %.19125, %bb3544 ], [ %.13119, %bb3569 ], [ %.13119, %bb3565 ], [ %.13119, %bb3583 ], [ %.13119, %bb3577 ], [ %.13119, %bb3634 ], [ %.13119, %bb3628 ], [ %.13119, %bb3647 ], [ %.13119, %bb4076 ], [ %.13119, %bb4096 ], [ %.13119, %bb3926 ], [ %.13119, %bb3946 ], [ %i411, %bb4138 ], [ %i411, %bb4126 ], [ %i411, %bb4210 ], [ %i411, %bb4198 ], [ %i411, %bb4282 ], [ %i411, %bb4270 ], [ %i411, %bb4354 ], [ %i411, %bb4342 ], [ %i411, %bb4426 ], [ %i411, %bb4414 ], [ %i411, %bb4499 ], [ %i411, %bb4573 ], [ %i411, %bb4647 ], [ %i411, %bb4721 ]
  %.21105 = phi i32 [ %i409, %bb4778 ], [ %i409, %bb4709 ], [ %i409, %bb468 ], [ %i409, %bb456 ], [ %i409, %bb540 ], [ %i409, %bb528 ], [ %i409, %bb612 ], [ %i409, %bb600 ], [ %i409, %bb684 ], [ %i409, %bb737 ], [ %i409, %bb672 ], [ %i409, %bb779 ], [ %i409, %bb749 ], [ %i409, %bb785 ], [ %i409, %bb822 ], [ %i409, %bb875 ], [ %i409, %bb898 ], [ %i409, %bb886 ], [ %i409, %bb970 ], [ %i409, %bb958 ], [ %i409, %bb1042 ], [ %i409, %bb1030 ], [ %i409, %bb1114 ], [ %i409, %bb1102 ], [ %i409, %bb1186 ], [ %i409, %bb1174 ], [ %i409, %bb1271 ], [ %i409, %bb1345 ], [ %i409, %bb1419 ], [ %i409, %bb1493 ], [ %i409, %bb1568 ], [ %i409, %bb1637 ], [ %i409, %bb1711 ], [ %i409, %bb1785 ], [ %i409, %bb1773 ], [ %i409, %bb1845 ], [ %i409, %bb1876 ], [ %i409, %bb1979 ], [ %i409, %bb2044 ], [ %i409, %bb2070 ], [ %i2066, %bb2059 ], [ %.084, %bb2142 ], [ %.084, %bb2131 ], [ %.387, %bb2217 ], [ %.387, %bb2270 ], [ %.589, %bb2348 ], [ %.791, %bb2401 ], [ %.892, %bb2425 ], [ %.993, %bb2497 ], [ %.488, %bb2671 ], [ %.1094, %bb2718 ], [ %.1195, %bb2768 ], [ %.1296, %bb2796 ], [ %.1195, %bb2854 ], [ %.1195, %bb2848 ], [ %.1498, %bb2877 ], [ %.1498, %bb2894 ], [ %.1599, %bb2941 ], [ %.16100, %bb2991 ], [ %.17101, %bb3019 ], [ %.16100, %bb3077 ], [ %.16100, %bb3071 ], [ %.16100, %bb3122 ], [ %.16100, %bb3137 ], [ %.1397, %bb3150 ], [ %.1397, %bb3367 ], [ %.18102, %bb3414 ], [ %.19103, %bb3464 ], [ %.20104, %bb3492 ], [ %.19103, %bb3550 ], [ %.19103, %bb3544 ], [ %.1397, %bb3569 ], [ %.1397, %bb3565 ], [ %.1397, %bb3583 ], [ %.1397, %bb3577 ], [ %.1397, %bb3634 ], [ %.1397, %bb3628 ], [ %.1397, %bb3647 ], [ %.1397, %bb4076 ], [ %.1397, %bb4096 ], [ %.1397, %bb3926 ], [ %.1397, %bb3946 ], [ %i409, %bb4138 ], [ %i409, %bb4126 ], [ %i409, %bb4210 ], [ %i409, %bb4198 ], [ %i409, %bb4282 ], [ %i409, %bb4270 ], [ %i409, %bb4354 ], [ %i409, %bb4342 ], [ %i409, %bb4426 ], [ %i409, %bb4414 ], [ %i409, %bb4499 ], [ %i409, %bb4573 ], [ %i409, %bb4647 ], [ %i409, %bb4721 ]
  %.2283 = phi i32 [ %i407, %bb4778 ], [ %i407, %bb4709 ], [ %i407, %bb468 ], [ %i407, %bb456 ], [ %i407, %bb540 ], [ %i407, %bb528 ], [ %i407, %bb612 ], [ %i407, %bb600 ], [ %i407, %bb684 ], [ %i407, %bb737 ], [ %i407, %bb672 ], [ %i407, %bb779 ], [ %i407, %bb749 ], [ %i407, %bb785 ], [ %i407, %bb822 ], [ %i407, %bb875 ], [ %i407, %bb898 ], [ %i407, %bb886 ], [ %i407, %bb970 ], [ %i407, %bb958 ], [ %i407, %bb1042 ], [ %i407, %bb1030 ], [ %i407, %bb1114 ], [ %i407, %bb1102 ], [ %i407, %bb1186 ], [ %i407, %bb1174 ], [ %i407, %bb1271 ], [ %i407, %bb1345 ], [ %i407, %bb1419 ], [ %i407, %bb1493 ], [ %i407, %bb1568 ], [ %i407, %bb1637 ], [ %i407, %bb1711 ], [ %i407, %bb1785 ], [ %i407, %bb1773 ], [ %i407, %bb1845 ], [ %i407, %bb1876 ], [ %i407, %bb1979 ], [ %i407, %bb2044 ], [ %.061, %bb2070 ], [ %.061, %bb2059 ], [ %.162, %bb2142 ], [ %.162, %bb2131 ], [ %.465, %bb2217 ], [ %.465, %bb2270 ], [ %.667, %bb2348 ], [ %.869, %bb2401 ], [ %.970, %bb2425 ], [ %.1071, %bb2497 ], [ %.566, %bb2671 ], [ %.1172, %bb2718 ], [ %.1273, %bb2768 ], [ %.1374, %bb2796 ], [ %.1273, %bb2854 ], [ %.1273, %bb2848 ], [ %.1576, %bb2877 ], [ %.1576, %bb2894 ], [ %.1677, %bb2941 ], [ %.1778, %bb2991 ], [ %.1879, %bb3019 ], [ %.1778, %bb3077 ], [ %.1778, %bb3071 ], [ %.1778, %bb3122 ], [ %.1778, %bb3137 ], [ %.1475, %bb3150 ], [ %.1475, %bb3367 ], [ %.1980, %bb3414 ], [ %.2081, %bb3464 ], [ %.2182, %bb3492 ], [ %.2081, %bb3550 ], [ %.2081, %bb3544 ], [ %.1475, %bb3569 ], [ %.1475, %bb3565 ], [ %.1475, %bb3583 ], [ %.1475, %bb3577 ], [ %.1475, %bb3634 ], [ %.1475, %bb3628 ], [ %.1475, %bb3647 ], [ %.1475, %bb4076 ], [ %.1475, %bb4096 ], [ %.1475, %bb3926 ], [ %.1475, %bb3946 ], [ %i407, %bb4138 ], [ %i407, %bb4126 ], [ %i407, %bb4210 ], [ %i407, %bb4198 ], [ %i407, %bb4282 ], [ %i407, %bb4270 ], [ %i407, %bb4354 ], [ %i407, %bb4342 ], [ %i407, %bb4426 ], [ %i407, %bb4414 ], [ %i407, %bb4499 ], [ %i407, %bb4573 ], [ %i407, %bb4647 ], [ %i407, %bb4721 ]
  %.1860 = phi i32 [ %i405, %bb4778 ], [ %i405, %bb4709 ], [ %i405, %bb468 ], [ %i405, %bb456 ], [ %i405, %bb540 ], [ %i405, %bb528 ], [ %i405, %bb612 ], [ %i405, %bb600 ], [ %i405, %bb684 ], [ %i405, %bb737 ], [ %i405, %bb672 ], [ %i405, %bb779 ], [ %i405, %bb749 ], [ %i405, %bb785 ], [ %i405, %bb822 ], [ %i405, %bb875 ], [ %i405, %bb898 ], [ %i405, %bb886 ], [ %i405, %bb970 ], [ %i405, %bb958 ], [ %i405, %bb1042 ], [ %i405, %bb1030 ], [ %i405, %bb1114 ], [ %i405, %bb1102 ], [ %i405, %bb1186 ], [ %i405, %bb1174 ], [ %i405, %bb1271 ], [ %i405, %bb1345 ], [ %i405, %bb1419 ], [ %i405, %bb1493 ], [ %i405, %bb1568 ], [ %i405, %bb1637 ], [ %i405, %bb1711 ], [ %i405, %bb1785 ], [ %i405, %bb1773 ], [ %i405, %bb1845 ], [ %i405, %bb1876 ], [ %i405, %bb1979 ], [ %i405, %bb2044 ], [ %i405, %bb2070 ], [ %i405, %bb2059 ], [ %i405, %bb2142 ], [ %i405, %bb2131 ], [ %i405, %bb2217 ], [ %i405, %bb2270 ], [ %.143, %bb2348 ], [ %.345, %bb2401 ], [ %.446, %bb2425 ], [ %.547, %bb2497 ], [ %.648, %bb2671 ], [ %.749, %bb2718 ], [ %.850, %bb2768 ], [ %.951, %bb2796 ], [ %.850, %bb2854 ], [ %.850, %bb2848 ], [ %.1153, %bb2877 ], [ %.1153, %bb2894 ], [ %.1254, %bb2941 ], [ %.1355, %bb2991 ], [ %.1456, %bb3019 ], [ %.1355, %bb3077 ], [ %.1355, %bb3071 ], [ %.1355, %bb3122 ], [ %.1355, %bb3137 ], [ %.1052, %bb3150 ], [ %.1052, %bb3367 ], [ %.1557, %bb3414 ], [ %.1658, %bb3464 ], [ %.1759, %bb3492 ], [ %.1658, %bb3550 ], [ %.1658, %bb3544 ], [ %.1052, %bb3569 ], [ %.1052, %bb3565 ], [ %.1052, %bb3583 ], [ %.1052, %bb3577 ], [ %.1052, %bb3634 ], [ %.1052, %bb3628 ], [ %.1052, %bb3647 ], [ %.1052, %bb4076 ], [ %.1052, %bb4096 ], [ %.1052, %bb3926 ], [ %.1052, %bb3946 ], [ %i405, %bb4138 ], [ %i405, %bb4126 ], [ %i405, %bb4210 ], [ %i405, %bb4198 ], [ %i405, %bb4282 ], [ %i405, %bb4270 ], [ %i405, %bb4354 ], [ %i405, %bb4342 ], [ %i405, %bb4426 ], [ %i405, %bb4414 ], [ %i405, %bb4499 ], [ %i405, %bb4573 ], [ %i405, %bb4647 ], [ %i405, %bb4721 ]
  %.2841 = phi i32 [ %i403, %bb4778 ], [ %i403, %bb4709 ], [ %i403, %bb468 ], [ %i403, %bb456 ], [ %i403, %bb540 ], [ %i403, %bb528 ], [ %i403, %bb612 ], [ %i403, %bb600 ], [ %i403, %bb684 ], [ %i403, %bb737 ], [ %i403, %bb672 ], [ %i403, %bb779 ], [ %i403, %bb749 ], [ %i403, %bb785 ], [ %i403, %bb822 ], [ %i403, %bb875 ], [ %i403, %bb898 ], [ %i403, %bb886 ], [ %i403, %bb970 ], [ %i403, %bb958 ], [ %i403, %bb1042 ], [ %i403, %bb1030 ], [ %i403, %bb1114 ], [ %i403, %bb1102 ], [ %i403, %bb1186 ], [ %i403, %bb1174 ], [ %i403, %bb1271 ], [ %i403, %bb1345 ], [ %i403, %bb1419 ], [ %i403, %bb1493 ], [ %i403, %bb1568 ], [ %i403, %bb1637 ], [ %i403, %bb1711 ], [ %i403, %bb1785 ], [ %i403, %bb1773 ], [ %i403, %bb1845 ], [ %i403, %bb1876 ], [ %.215, %bb1979 ], [ %.013, %bb2044 ], [ %.417, %bb2070 ], [ %.417, %bb2059 ], [ %.518, %bb2142 ], [ %.518, %bb2131 ], [ %.821, %bb2217 ], [ %i2271, %bb2270 ], [ %.1023, %bb2348 ], [ %.1225, %bb2401 ], [ %.1326, %bb2425 ], [ %.1427, %bb2497 ], [ %.922, %bb2671 ], [ %.1528, %bb2718 ], [ %.1629, %bb2768 ], [ %.1730, %bb2796 ], [ %.1629, %bb2854 ], [ %.1629, %bb2848 ], [ %.1932, %bb2877 ], [ %.1932, %bb2894 ], [ %.2033, %bb2941 ], [ %.2134, %bb2991 ], [ %.2235, %bb3019 ], [ %.2134, %bb3077 ], [ %.2134, %bb3071 ], [ %.2134, %bb3122 ], [ %.2134, %bb3137 ], [ %.1831, %bb3150 ], [ %.1831, %bb3367 ], [ %.2336, %bb3414 ], [ %.2437, %bb3464 ], [ %.2538, %bb3492 ], [ %.2437, %bb3550 ], [ %.2437, %bb3544 ], [ %.1831, %bb3569 ], [ %.1831, %bb3565 ], [ %.1831, %bb3583 ], [ %.1831, %bb3577 ], [ %.1831, %bb3634 ], [ %.1831, %bb3628 ], [ %.1831, %bb3647 ], [ %i3804, %bb3946 ], [ %i3804, %bb3926 ], [ %.1831, %bb4096 ], [ %.1831, %bb4076 ], [ %i403, %bb4138 ], [ %i403, %bb4126 ], [ %i403, %bb4210 ], [ %i403, %bb4198 ], [ %i403, %bb4282 ], [ %i403, %bb4270 ], [ %i403, %bb4354 ], [ %i403, %bb4342 ], [ %i403, %bb4426 ], [ %i403, %bb4414 ], [ %i403, %bb4499 ], [ %i403, %bb4573 ], [ %i403, %bb4647 ], [ %i403, %bb4721 ]
  %.42 = phi i32 [ %i401, %bb4778 ], [ %i401, %bb4709 ], [ %i401, %bb468 ], [ %i401, %bb456 ], [ %i401, %bb540 ], [ %i401, %bb528 ], [ %i401, %bb612 ], [ %i401, %bb600 ], [ %i401, %bb684 ], [ %i401, %bb737 ], [ %i401, %bb672 ], [ %i401, %bb779 ], [ %i401, %bb749 ], [ %i401, %bb785 ], [ %i401, %bb822 ], [ %i401, %bb875 ], [ %i401, %bb898 ], [ %i401, %bb886 ], [ %i401, %bb970 ], [ %i401, %bb958 ], [ %i401, %bb1042 ], [ %i401, %bb1030 ], [ %i401, %bb1114 ], [ %i401, %bb1102 ], [ %i401, %bb1186 ], [ %i401, %bb1174 ], [ %i401, %bb1271 ], [ %i401, %bb1345 ], [ %i401, %bb1419 ], [ %i401, %bb1493 ], [ %i401, %bb1568 ], [ %i401, %bb1637 ], [ %i401, %bb1711 ], [ %i401, %bb1785 ], [ %i401, %bb1773 ], [ %i401, %bb1845 ], [ %.110, %bb1876 ], [ %.5, %bb1979 ], [ %.3, %bb2044 ], [ %.7, %bb2070 ], [ %.7, %bb2059 ], [ %.8, %bb2142 ], [ %.8, %bb2131 ], [ %.11, %bb2217 ], [ %.11, %bb2270 ], [ %.14, %bb2348 ], [ %.16, %bb2401 ], [ %.1712, %bb2425 ], [ %.18, %bb2497 ], [ %.20, %bb2671 ], [ %.21, %bb2718 ], [ %.22, %bb2768 ], [ %.23, %bb2796 ], [ %.22, %bb2854 ], [ %.22, %bb2848 ], [ %.25, %bb2877 ], [ %.25, %bb2894 ], [ %.26, %bb2941 ], [ %.27, %bb2991 ], [ %.28, %bb3019 ], [ %.27, %bb3077 ], [ %.27, %bb3071 ], [ %.27, %bb3122 ], [ %.27, %bb3137 ], [ %.24, %bb3150 ], [ %.24, %bb3367 ], [ %.29, %bb3414 ], [ %.30, %bb3464 ], [ %.31, %bb3492 ], [ %.30, %bb3550 ], [ %.30, %bb3544 ], [ %.24, %bb3569 ], [ %.24, %bb3565 ], [ %.32, %bb3583 ], [ %.32, %bb3577 ], [ %.35, %bb3634 ], [ %.35, %bb3628 ], [ %.36, %bb3647 ], [ %.2639, %bb3946 ], [ %.2639, %bb3926 ], [ %.40, %bb4096 ], [ %.40, %bb4076 ], [ %i401, %bb4138 ], [ %i401, %bb4126 ], [ %i401, %bb4210 ], [ %i401, %bb4198 ], [ %i401, %bb4282 ], [ %i401, %bb4270 ], [ %i401, %bb4354 ], [ %i401, %bb4342 ], [ %i401, %bb4426 ], [ %i401, %bb4414 ], [ %i401, %bb4499 ], [ %i401, %bb4573 ], [ %i401, %bb4647 ], [ %i401, %bb4721 ]
  %.03 = phi i32 [ 0, %bb4778 ], [ 4, %bb4709 ], [ 0, %bb468 ], [ -5, %bb456 ], [ 0, %bb540 ], [ -5, %bb528 ], [ 0, %bb612 ], [ -5, %bb600 ], [ 0, %bb684 ], [ -5, %bb737 ], [ -5, %bb672 ], [ -3, %bb779 ], [ -3, %bb749 ], [ -3, %bb785 ], [ 0, %bb822 ], [ -4, %bb875 ], [ 0, %bb898 ], [ -4, %bb886 ], [ 0, %bb970 ], [ -4, %bb958 ], [ 0, %bb1042 ], [ -4, %bb1030 ], [ 0, %bb1114 ], [ -4, %bb1102 ], [ 0, %bb1186 ], [ -4, %bb1174 ], [ 0, %bb1271 ], [ 0, %bb1345 ], [ 0, %bb1419 ], [ 0, %bb1493 ], [ 0, %bb1568 ], [ 0, %bb1637 ], [ 0, %bb1711 ], [ 0, %bb1785 ], [ -4, %bb1773 ], [ -4, %bb1845 ], [ 0, %bb1876 ], [ 0, %bb1979 ], [ -4, %bb2044 ], [ 0, %bb2070 ], [ -4, %bb2059 ], [ 0, %bb2142 ], [ -4, %bb2131 ], [ 0, %bb2217 ], [ -4, %bb2270 ], [ 0, %bb2348 ], [ -4, %bb2401 ], [ 0, %bb2425 ], [ 0, %bb2497 ], [ -4, %bb2671 ], [ 0, %bb2718 ], [ -4, %bb2768 ], [ 0, %bb2796 ], [ -4, %bb2854 ], [ -4, %bb2848 ], [ -4, %bb2877 ], [ -4, %bb2894 ], [ 0, %bb2941 ], [ -4, %bb2991 ], [ 0, %bb3019 ], [ -4, %bb3077 ], [ -4, %bb3071 ], [ -4, %bb3122 ], [ -4, %bb3137 ], [ -4, %bb3150 ], [ -4, %bb3367 ], [ 0, %bb3414 ], [ -4, %bb3464 ], [ 0, %bb3492 ], [ -4, %bb3550 ], [ -4, %bb3544 ], [ -4, %bb3569 ], [ -4, %bb3565 ], [ -4, %bb3583 ], [ -4, %bb3577 ], [ -4, %bb3634 ], [ -4, %bb3628 ], [ -4, %bb3647 ], [ 0, %bb4076 ], [ 0, %bb4096 ], [ 0, %bb3926 ], [ 0, %bb3946 ], [ 0, %bb4138 ], [ -4, %bb4126 ], [ 0, %bb4210 ], [ -4, %bb4198 ], [ 0, %bb4282 ], [ -4, %bb4270 ], [ 0, %bb4354 ], [ -4, %bb4342 ], [ 0, %bb4426 ], [ -4, %bb4414 ], [ 0, %bb4499 ], [ 0, %bb4573 ], [ 0, %bb4647 ], [ 0, %bb4721 ]
  %i4781 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 40
  store i32 %.42, ptr %i4781, align 4
  %i4782 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 41
  store i32 %.2841, ptr %i4782, align 8
  %i4783 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 42
  store i32 %.1860, ptr %i4783, align 4
  %i4784 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 43
  store i32 %.2283, ptr %i4784, align 8
  %i4785 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 44
  store i32 %.21105, ptr %i4785, align 4
  %i4786 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 45
  store i32 %.21127, ptr %i4786, align 8
  %i4787 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 46
  store i32 %.11139, ptr %i4787, align 4
  %i4788 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 47
  store i32 %.14154, ptr %i4788, align 8
  %i4789 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 48
  store i32 %.14169, ptr %i4789, align 4
  %i4790 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 49
  store i32 %.8178, ptr %i4790, align 8
  %i4791 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 50
  store i32 %.11190, ptr %i4791, align 4
  %i4792 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 51
  store i32 %.14205, ptr %i4792, align 8
  %i4793 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 52
  store i32 %.13219, ptr %i4793, align 4
  %i4794 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 53
  store i32 %.8228, ptr %i4794, align 8
  %i4795 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 54
  store i32 %.18247, ptr %i4795, align 4
  %i4796 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 55
  store i32 %i431, ptr %i4796, align 8
  %i4797 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 56
  store i32 %.11260, ptr %i4797, align 4
  %i4798 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 57
  store i32 %.10271, ptr %i4798, align 8
  %i4799 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 58
  store i32 %.10283, ptr %i4799, align 4
  %i4800 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 59
  store i32 %.14298, ptr %i4800, align 8
  %i4801 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 60
  store i32 %.14313, ptr %i4801, align 4
  %i4802 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 61
  store ptr %.14328, ptr %i4802, align 8
  %i4803 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 62
  store ptr %.14343, ptr %i4803, align 8
  %i4804 = getelementptr inbounds %struct.DState, ptr %arg, i32 0, i32 63
  store ptr %.14358, ptr %i4804, align 8
  br label %bb4805

bb4805:                                           ; preds = %bb4088, %bb4026, %bb3938, %bb3861, %bb4780
  %.0 = phi i32 [ %.03, %bb4780 ], [ 1, %bb3861 ], [ 1, %bb3938 ], [ 1, %bb4026 ], [ 1, %bb4088 ]
  ret i32 %.0
}

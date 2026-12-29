module
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksDispatch
public import FormalProof4FHE.HasteBoots.HayateRustLocals

@[expose] public section
-- Generated from local reads by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 30000000

namespace plainEntry
def definitions : Nat → Term
  | 1 => .arg 0
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .unary .shared (.unary .deref (.reg 1))
  | 8 => .unary .shared (.unary .deref (.reg 3))
  | 9 => .unary .shared (.unary .deref (.reg 4))
  | 10 => .absent
  | 11 => .unary .shared (.unary .deref (.reg 5))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 6,.opaque,.reg 8,.reg 9,.reg 10,.reg 11]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end plainEntry

namespace liftEntry
def definitions : Nat → Term
  | 1 => .arg 0
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .arg 5
  | 7 => .unary .shared (.unary .deref (.reg 1))
  | 9 => .unary .shared (.unary .deref (.reg 3))
  | 10 => .unary .shared (.unary .deref (.reg 4))
  | 11 => .unary .someValue (.reg 12)
  | 12 => .unary .shared (.unary .deref (.reg 5))
  | 13 => .unary .shared (.unary .deref (.reg 6))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 7,.opaque,.reg 9,.reg 10,.reg 11,.reg 13]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨3,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end liftEntry

namespace dispatch
def definitions : Nat → Term
  | 1 => .arg 0
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .arg 5
  | 7 => .unary .length (.reg 8)
  | 8 => .unary .shared (.unary .deref (.reg 3))
  | 9 => .unary .length (.reg 10)
  | 10 => .unary .shared (.unary .deref (.reg 4))
  | 12 => .reg 7
  | 14 => .reg 9
  | 16 => .ret 24
  | 17 => .unary .shared (.unary .deref (.reg 1))
  | 18 => .field 0 (.reg 20)
  | 19 => .field 1 (.reg 20)
  | 20 => .ret 1
  | 21 => .unary .shared (.unary .deref (.reg 3))
  | 22 => .reg 30
  | 23 => .unary .branch (.reg 24)
  | 24 => .ret 2
  | 25 => .unary .shared (.unary .deref (.reg 1))
  | 26 => .unary .shared (.unary .deref (.reg 4))
  | 30 => .unary .payload (.reg 23)
  | 34 => .unary .shared (.unary .deref (.reg 4))
  | 35 => .binary .prepend (.reg 36) (.empty)
  | 36 => .unary .shared (.reg 7)
  | 41 => .reg 53
  | 42 => .unary .branch (.reg 43)
  | 43 => .ret 4
  | 44 => .unary .shared (.unary .deref (.reg 4))
  | 45 => .unary .shared (.unary .deref (.reg 46))
  | 46 => .unary .deref (.reg 47)
  | 47 => .unary .shared (.unary .deref (.reg 48))
  | 48 => .unary .shared (.reg 22)
  | 49 => .field 1 (.unary .deref (.reg 1))
  | 53 => .unary .payload (.reg 42)
  | 54 => .ret 5
  | 55 => .unary .shared (.unary .deref (.reg 4))
  | 56 => .field 1 (.unary .deref (.reg 1))
  | 57 => .binary .pair (.reg 58) (.reg 59)
  | 58 => .unary .shared (.field 7 (.unary .deref (.reg 1)))
  | 59 => .reg 6
  | 60 => .unary .discriminant (.unary .deref (.reg 819))
  | 61 => .unary .discriminant (.unary .deref (.reg 818))
  | 62 => .unary .shared (.field 0 (.unary .deref (.reg 823)))
  | 63 => .unary .shared (.field 0 (.unary .deref (.reg 824)))
  | 65 => .unary .shared (.field 8 (.unary .deref (.reg 1)))
  | 66 => .field 6 (.unary .deref (.reg 1))
  | 69 => .unary .shared (.unary .deref (.reg 1))
  | 71 => .unary .shared (.unary .deref (.reg 72))
  | 72 => .unary .deref (.reg 73)
  | 73 => .unary .shared (.unary .deref (.reg 74))
  | 74 => .unary .shared (.reg 18)
  | 75 => .unary .shared (.unary .deref (.reg 76))
  | 76 => .unary .deref (.reg 77)
  | 77 => .unary .shared (.unary .deref (.reg 78))
  | 78 => .unary .shared (.reg 54)
  | 79 => .unary .shared (.unary .deref (.reg 80))
  | 80 => .unary .deref (.reg 81)
  | 81 => .unary .shared (.unary .deref (.reg 82))
  | 82 => .unary .shared (.reg 22)
  | 83 => .unary .shared (.unary .deref (.reg 84))
  | 84 => .unary .deref (.reg 85)
  | 85 => .unary .shared (.unary .deref (.reg 86))
  | 86 => .unary .shared (.reg 41)
  | 87 => .reg 16
  | 88 => .ret 9
  | 91 => .unary .shared (.unary .deref (.reg 4))
  | 94 => .unary .shared (.unary .deref (.reg 1))
  | 95 => .unary .shared (.unary .deref (.reg 62))
  | 98 => .unary .shared (.unary .deref (.reg 99))
  | 99 => .unary .deref (.reg 100)
  | 100 => .unary .shared (.unary .deref (.reg 101))
  | 101 => .unary .shared (.reg 19)
  | 102 => .unary .shared (.unary .deref (.reg 4))
  | 103 => .unary .shared (.unary .deref (.reg 104))
  | 104 => .unary .deref (.reg 105)
  | 105 => .unary .shared (.unary .deref (.reg 106))
  | 106 => .unary .shared (.reg 41)
  | 107 => .unary .shared (.unary .deref (.reg 108))
  | 108 => .unary .deref (.reg 109)
  | 109 => .unary .shared (.unary .deref (.reg 110))
  | 110 => .unary .shared (.reg 22)
  | 111 => .reg 88
  | 112 => .unary .shared (.unary .deref (.reg 63))
  | 117 => .ret 17
  | 131 => .unary .shared (.field 0 (.unary .deref (.reg 821)))
  | 132 => .unary .shared (.field 0 (.unary .deref (.reg 822)))
  | 134 => .unary .shared (.field 8 (.unary .deref (.reg 1)))
  | 135 => .field 6 (.unary .deref (.reg 1))
  | 138 => .unary .shared (.unary .deref (.reg 1))
  | 140 => .unary .shared (.unary .deref (.reg 141))
  | 141 => .unary .deref (.reg 142)
  | 142 => .unary .shared (.unary .deref (.reg 143))
  | 143 => .unary .shared (.reg 18)
  | 144 => .unary .shared (.unary .deref (.reg 145))
  | 145 => .unary .deref (.reg 146)
  | 146 => .unary .shared (.unary .deref (.reg 147))
  | 147 => .unary .shared (.reg 54)
  | 148 => .unary .shared (.unary .deref (.reg 149))
  | 149 => .unary .deref (.reg 150)
  | 150 => .unary .shared (.unary .deref (.reg 151))
  | 151 => .unary .shared (.reg 22)
  | 152 => .unary .shared (.unary .deref (.reg 153))
  | 153 => .unary .deref (.reg 154)
  | 154 => .unary .shared (.unary .deref (.reg 155))
  | 155 => .unary .shared (.reg 41)
  | 156 => .reg 16
  | 169 => .unary .slice (.reg 170)
  | 170 => .unary .shared (.unary .deref (.reg 171))
  | 171 => .reg 850
  | 176 => .unary .slice (.reg 177)
  | 177 => .unary .shared (.unary .deref (.reg 178))
  | 178 => .reg 848
  | 213 => .unary .slice (.reg 214)
  | 214 => .unary .shared (.unary .deref (.reg 215))
  | 215 => .reg 852
  | 216 => .unary .shared (.unary .deref (.reg 217))
  | 217 => .unary .shared (.field 0 (.unary .deref (.reg 132)))
  | 220 => .unary .slice (.reg 221)
  | 221 => .unary .shared (.unary .deref (.reg 222))
  | 222 => .reg 854
  | 327 => .field 6 (.unary .deref (.reg 1))
  | 330 => .unary .shared (.unary .deref (.reg 131))
  | 333 => .unary .shared (.unary .deref (.reg 334))
  | 334 => .unary .deref (.reg 335)
  | 335 => .unary .shared (.unary .deref (.reg 336))
  | 336 => .unary .shared (.reg 19)
  | 341 => .unary .shared (.unary .deref (.reg 342))
  | 342 => .unary .shared (.field 1 (.unary .deref (.reg 132)))
  | 350 => .unary .shared (.unary .deref (.reg 131))
  | 353 => .unary .shared (.unary .deref (.reg 354))
  | 354 => .unary .deref (.reg 355)
  | 355 => .unary .shared (.unary .deref (.reg 356))
  | 356 => .unary .shared (.reg 19)
  | 361 => .unary .shared (.unary .deref (.reg 362))
  | 362 => .unary .shared (.field 1 (.unary .deref (.reg 132)))
  | 368 => .ret 18
  | 382 => .unary .shared (.field 0 (.unary .deref (.reg 820)))
  | 383 => .binary .common (.binary .common (.unary .shared (.field 0 (.unary .deref (.reg 390)))) (.unary .shared (.unary .deref (.reg 394)))) (.unary .shared (.unary .deref (.reg 398)))
  | 384 => .binary .pair (.reg 385) (.reg 386)
  | 385 => .field 8 (.unary .deref (.reg 1))
  | 386 => .reg 6
  | 387 => .unary .discriminant (.unary .deref (.reg 826))
  | 388 => .unary .discriminant (.unary .deref (.reg 827))
  | 389 => .unary .discriminant (.field 0 (.reg 384))
  | 390 => .unary .shared (.field 0 (.unary .deref (.reg 830)))
  | 391 => .unary .shared (.field 0 (.unary .deref (.reg 829)))
  | 393 => .field 6 (.unary .deref (.reg 1))
  | 394 => .unary .shared (.field 0 (.unary .deref (.reg 391)))
  | 395 => .unary .shared (.field 0 (.unary .deref (.reg 828)))
  | 397 => .field 6 (.unary .deref (.reg 1))
  | 398 => .unary .shared (.field 0 (.unary .deref (.reg 395)))
  | 400 => .field 1 (.unary .deref (.reg 382))
  | 401 => .field 2 (.unary .deref (.reg 382))
  | 402 => .binary .sub (.reg 403) (.reg 404)
  | 403 => .field 0 (.unary .deref (.reg 1))
  | 404 => .reg 400
  | 405 => .reg 419
  | 406 => .unary .branch (.reg 407)
  | 407 => .ret 6
  | 408 => .reg 5
  | 409 => .reg 7
  | 410 => .reg 401
  | 411 => .unary .shared (.unary .deref (.reg 412))
  | 412 => .unary .deref (.reg 413)
  | 413 => .unary .shared (.unary .deref (.reg 414))
  | 414 => .unary .shared (.reg 22)
  | 415 => .reg 56
  | 419 => .unary .payload (.reg 406)
  | 420 => .reg 445
  | 421 => .unary .branch (.reg 422)
  | 422 => .ret 7
  | 423 => .unary .shared (.unary .deref (.reg 4))
  | 424 => .unary .shared (.unary .deref (.reg 425))
  | 425 => .unary .deref (.reg 426)
  | 426 => .unary .shared (.unary .deref (.reg 427))
  | 427 => .unary .shared (.reg 405)
  | 428 => .unary .shared (.unary .deref (.reg 429))
  | 429 => .unary .deref (.reg 430)
  | 430 => .unary .shared (.unary .deref (.reg 383))
  | 431 => .reg 56
  | 432 => .reg 402
  | 433 => .reg 400
  | 434 => .unary .shared (.unary .deref (.reg 435))
  | 435 => .unary .deref (.reg 436)
  | 436 => .unary .shared (.unary .deref (.reg 437))
  | 437 => .unary .shared (.reg 22)
  | 438 => .unary .shared (.unary .deref (.reg 439))
  | 439 => .unary .deref (.reg 440)
  | 440 => .unary .shared (.unary .deref (.reg 441))
  | 441 => .unary .shared (.reg 41)
  | 445 => .unary .payload (.reg 421)
  | 447 => .unary .shared (.unary .deref (.reg 1))
  | 449 => .unary .shared (.unary .deref (.reg 450))
  | 450 => .unary .deref (.reg 451)
  | 451 => .unary .shared (.unary .deref (.reg 452))
  | 452 => .unary .shared (.reg 18)
  | 453 => .unary .shared (.unary .deref (.reg 454))
  | 454 => .unary .deref (.reg 455)
  | 455 => .unary .shared (.unary .deref (.reg 456))
  | 456 => .unary .shared (.reg 54)
  | 457 => .unary .shared (.unary .deref (.reg 458))
  | 458 => .unary .deref (.reg 459)
  | 459 => .unary .shared (.unary .deref (.reg 460))
  | 460 => .unary .shared (.reg 22)
  | 461 => .unary .shared (.unary .deref (.reg 462))
  | 462 => .unary .deref (.reg 463)
  | 463 => .unary .shared (.unary .deref (.reg 464))
  | 464 => .unary .shared (.reg 41)
  | 465 => .reg 16
  | 466 => .ret 10
  | 469 => .unary .shared (.unary .deref (.reg 4))
  | 470 => .unary .present (.reg 471)
  | 471 => .unary .shared (.reg 5)
  | 472 => .unary .shared (.unary .deref (.reg 473))
  | 473 => .unary .deref (.reg 474)
  | 474 => .unary .shared (.unary .deref (.reg 475))
  | 475 => .unary .shared (.reg 405)
  | 476 => .unary .shared (.unary .deref (.reg 477))
  | 477 => .unary .deref (.reg 478)
  | 478 => .unary .shared (.unary .deref (.reg 479))
  | 479 => .unary .shared (.reg 420)
  | 480 => .unary .discriminant (.unary .deref (.reg 6))
  | 481 => .unary .shared (.field 0 (.unary .deref (.reg 6)))
  | 484 => .unary .shared (.unary .deref (.reg 1))
  | 485 => .unary .shared (.unary .deref (.reg 382))
  | 488 => .unary .shared (.unary .deref (.reg 489))
  | 489 => .unary .deref (.reg 490)
  | 490 => .unary .shared (.unary .deref (.reg 491))
  | 491 => .unary .shared (.reg 19)
  | 492 => .unary .shared (.unary .deref (.reg 4))
  | 493 => .unary .shared (.unary .deref (.reg 494))
  | 494 => .unary .deref (.reg 495)
  | 495 => .unary .shared (.unary .deref (.reg 496))
  | 496 => .unary .shared (.reg 405)
  | 497 => .unary .shared (.unary .deref (.reg 498))
  | 498 => .unary .deref (.reg 499)
  | 499 => .unary .shared (.unary .deref (.reg 500))
  | 500 => .unary .shared (.reg 420)
  | 501 => .unary .shared (.unary .deref (.reg 502))
  | 502 => .unary .deref (.reg 503)
  | 503 => .unary .shared (.unary .deref (.reg 504))
  | 504 => .unary .shared (.reg 22)
  | 505 => .reg 466
  | 506 => .unary .shared (.unary .deref (.reg 481))
  | 511 => .ret 19
  | 525 => .unary .discriminant (.unary .deref (.reg 6))
  | 526 => .unary .shared (.field 0 (.unary .deref (.reg 6)))
  | 529 => .unary .shared (.unary .deref (.reg 1))
  | 530 => .unary .shared (.unary .deref (.reg 382))
  | 533 => .unary .shared (.unary .deref (.reg 534))
  | 534 => .unary .deref (.reg 535)
  | 535 => .unary .shared (.unary .deref (.reg 536))
  | 536 => .unary .shared (.reg 19)
  | 537 => .unary .shared (.unary .deref (.reg 4))
  | 538 => .unary .shared (.unary .deref (.reg 539))
  | 539 => .unary .deref (.reg 540)
  | 540 => .unary .shared (.unary .deref (.reg 541))
  | 541 => .unary .shared (.reg 405)
  | 542 => .unary .shared (.unary .deref (.reg 543))
  | 543 => .unary .deref (.reg 544)
  | 544 => .unary .shared (.unary .deref (.reg 545))
  | 545 => .unary .shared (.reg 420)
  | 546 => .unary .shared (.unary .deref (.reg 547))
  | 547 => .unary .deref (.reg 548)
  | 548 => .unary .shared (.unary .deref (.reg 549))
  | 549 => .unary .shared (.reg 22)
  | 550 => .reg 466
  | 551 => .unary .shared (.unary .deref (.reg 526))
  | 556 => .ret 20
  | 571 => .unary .shared (.field 0 (.unary .deref (.reg 6)))
  | 572 => .unary .discriminant (.unary .deref (.reg 6))
  | 625 => .unary .slice (.reg 626)
  | 626 => .unary .shared (.unary .deref (.reg 627))
  | 627 => .reg 856
  | 628 => .unary .shared (.unary .deref (.reg 629))
  | 629 => .unary .shared (.field 1 (.unary .deref (.reg 571)))
  | 632 => .unary .slice (.reg 633)
  | 633 => .unary .shared (.unary .deref (.reg 634))
  | 634 => .reg 858
  | 777 => .unary .shared (.unary .deref (.reg 382))
  | 780 => .unary .shared (.unary .deref (.reg 781))
  | 781 => .unary .deref (.reg 782)
  | 782 => .unary .shared (.unary .deref (.reg 783))
  | 783 => .unary .shared (.reg 19)
  | 788 => .unary .shared (.unary .deref (.reg 789))
  | 789 => .unary .shared (.field 2 (.unary .deref (.reg 571)))
  | 803 => .ret 21
  | 818 => .field 0 (.reg 57)
  | 819 => .field 1 (.reg 57)
  | 820 => .field 0 (.reg 57)
  | 821 => .field 0 (.reg 57)
  | 822 => .field 1 (.reg 57)
  | 823 => .field 0 (.reg 57)
  | 824 => .field 1 (.reg 57)
  | 826 => .field 1 (.reg 384)
  | 827 => .field 1 (.reg 384)
  | 828 => .field 1 (.reg 384)
  | 829 => .field 1 (.reg 384)
  | 830 => .field 1 (.reg 384)
  | 847 => .bytes [87,72,73,82,32,100,101,102,101,114,114,101,100,32,98,97,116,99,104,32,103,97,109,109,97,32,118,49]
  | 848 => .unary .shared (.reg 847)
  | 849 => .bytes [87,72,73,82,32,100,101,102,101,114,114,101,100,32,115,116,97,103,101,32,118,105,114,116,117,97,108,32,78,84,84,32,118,49]
  | 850 => .unary .shared (.reg 849)
  | 851 => .bytes [87,72,73,82,32,100,101,102,101,114,114,101,100,32,99,114,111,115,115,32,101,118,97,108,115,32,118,49]
  | 852 => .unary .shared (.reg 851)
  | 853 => .bytes [87,72,73,82,32,100,101,102,101,114,114,101,100,32,115,116,97,103,101,32,98,101,116,97,32,118,49]
  | 854 => .unary .shared (.reg 853)
  | 855 => .bytes [76,105,102,116,87,72,73,82,32,100,101,102,101,114,114,101,100,32,99,114,111,115,115,32,101,118,97,108,115,32,118,49]
  | 856 => .unary .shared (.reg 855)
  | 857 => .bytes [76,105,102,116,87,72,73,82,32,100,101,102,101,114,114,101,100,32,115,116,97,103,101,32,98,101,116,97,32,118,49]
  | 858 => .unary .shared (.reg 857)
  | _ => .opaque
def arguments : Nat → List Term
  | 18 => [.reg 17]
  | 20 => []
  | 24 => [.reg 21]
  | 28 => [.reg 25,.reg 26]
  | 50 => [.reg 34,.reg 35]
  | 84 => [.reg 44,.reg 45,.reg 49]
  | 100 => [.reg 55]
  | 182 => [.reg 408,.reg 409,.reg 410,.reg 411,.reg 415]
  | 216 => []
  | 218 => [.reg 138,.opaque,.reg 140,.reg 144,.reg 148,.reg 152,.reg 156]
  | 220 => [.reg 69,.opaque,.reg 71,.reg 75,.reg 79,.reg 83,.reg 87]
  | 230 => [.opaque,.reg 91]
  | 268 => [.reg 423,.reg 424,.reg 428,.reg 431,.reg 432,.reg 433,.reg 434,.reg 438]
  | 272 => [.opaque,.reg 176]
  | 274 => [.reg 94,.reg 95,.opaque,.reg 98,.reg 102,.reg 103,.reg 107,.reg 111,.reg 112]
  | 286 => [.opaque,.reg 169,.opaque]
  | 302 => [.opaque]
  | 332 => [.opaque,.opaque]
  | 358 => [.opaque,.reg 213,.reg 216]
  | 366 => [.reg 447,.opaque,.reg 449,.reg 453,.reg 457,.reg 461,.reg 465]
  | 370 => [.opaque,.reg 220]
  | 410 => [.opaque,.reg 469,.reg 470,.reg 472,.reg 476]
  | 470 => [.reg 484,.reg 485,.opaque,.reg 488,.reg 492,.reg 493,.reg 497,.reg 501,.reg 505,.reg 506]
  | 486 => [.reg 529,.reg 530,.opaque,.reg 533,.reg 537,.reg 538,.reg 542,.reg 546,.reg 550,.reg 551]
  | 504 => [.opaque]
  | 524 => [.opaque]
  | 538 => [.opaque,.opaque]
  | 552 => [.reg 330,.opaque,.reg 333,.opaque,.reg 341,.opaque]
  | 554 => [.reg 350,.opaque,.reg 353,.opaque,.reg 361,.opaque]
  | 562 => [.opaque,.opaque]
  | 636 => [.opaque]
  | 666 => [.opaque,.reg 625,.reg 628]
  | 672 => [.opaque,.opaque]
  | 682 => [.opaque,.reg 632]
  | 800 => [.reg 777,.opaque,.reg 780,.opaque,.reg 788,.opaque]
  | 814 => [.opaque]
  | 830 => [.opaque,.opaque]
  | _ => []
def observations : Nat → Term
  | 5 => .reg 12
  | 7 => .reg 14
  | 55 => .reg 61
  | 58 => .reg 60
  | 59 => .reg 389
  | 64 => .reg 387
  | 65 => .reg 388
  | 69 => .reg 134
  | 70 => .reg 65
  | 72 => .reg 393
  | 73 => .reg 397
  | 77 => .reg 135
  | 80 => .reg 66
  | 160 => .reg 117
  | 210 => .reg 480
  | 215 => .reg 525
  | 220 => .reg 572
  | 251 => .reg 327
  | 261 => .reg 511
  | 273 => .reg 556
  | 328 => .reg 368
  | 412 => .reg 803
  | _ => .opaque
def equations : Equations := ⟨10,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end dispatch

namespace plainEntryTrait
def definitions : Nat → Term
  | 1 => .arg 0
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .unary .shared (.unary .deref (.reg 1))
  | 8 => .unary .shared (.unary .deref (.reg 3))
  | 9 => .unary .shared (.unary .deref (.reg 4))
  | 10 => .unary .shared (.unary .deref (.reg 5))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 6,.opaque,.reg 8,.reg 9,.reg 10]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end plainEntryTrait

namespace liftEntryTrait
def definitions : Nat → Term
  | 1 => .arg 0
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .arg 5
  | 7 => .unary .shared (.unary .deref (.reg 1))
  | 9 => .unary .shared (.unary .deref (.reg 3))
  | 10 => .unary .shared (.unary .deref (.reg 4))
  | 11 => .unary .shared (.unary .deref (.reg 5))
  | 12 => .unary .shared (.unary .deref (.reg 6))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 7,.opaque,.reg 9,.reg 10,.reg 11,.reg 12]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end liftEntryTrait


end FormalProof4FHE.HasteBoots.HayateRustSource

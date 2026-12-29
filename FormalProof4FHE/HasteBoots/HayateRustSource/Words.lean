module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Assertions

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource.Words

open Assertions (Operand)

inductive Op
  | add | sub | mul | shl | div | rem | band | bor
  | lt | le | gt | ge | eq | ne
  deriving DecidableEq

inductive Expr
  | constant (n : Nat)
  | binary (op : Op) (x y : Operand)
  deriving DecidableEq

structure Write where
  ordinal : Nat
  slot : Nat
  value : Expr

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def v16 : Nat → List Write
  | 0 => [⟨12,62,.constant 0⟩]
  | 42 => [⟨2,62,.constant 1⟩]
  | 49 => [⟨0,62,.constant 0⟩]
  | 51 => [⟨14,62,.constant 0⟩]
  | 53 => [⟨0,62,.constant 0⟩]
  | _ => []

def batch16 : Nat → List Write
  | 0 => [⟨12,62,.constant 0⟩]
  | 42 => [⟨2,62,.constant 1⟩]
  | 49 => [⟨0,62,.constant 0⟩]
  | 51 => [⟨14,62,.constant 0⟩]
  | 53 => [⟨0,62,.constant 0⟩]
  | _ => []

def general : Nat → List Write
  | 0 => [⟨12,62,.constant 0⟩]
  | 42 => [⟨2,62,.constant 1⟩]
  | 49 => [⟨0,62,.constant 0⟩]
  | 51 => [⟨14,62,.constant 0⟩]
  | 53 => [⟨0,62,.constant 0⟩]
  | _ => []

def direct : Nat → List Write
  | 0 => [⟨108,469,.constant 0⟩,
          ⟨109,471,.constant 0⟩,
          ⟨110,468,.constant 0⟩,
          ⟨111,467,.constant 0⟩,
          ⟨112,464,.constant 0⟩,
          ⟨113,470,.constant 0⟩,
          ⟨114,474,.constant 0⟩,
          ⟨115,473,.constant 0⟩,
          ⟨116,472,.constant 0⟩,
          ⟨117,466,.constant 0⟩,
          ⟨118,465,.constant 0⟩,
          ⟨119,469,.constant 1⟩]
  | 59 => [⟨0,474,.constant 1⟩]
  | 65 => [⟨0,474,.constant 0⟩]
  | 66 => [⟨0,474,.constant 0⟩]
  | 67 => [⟨4,72,.binary .mul (.literal 2) (.reg 73)⟩,
          ⟨5,71,.binary .add (.reg 72) (.literal 1)⟩,
          ⟨6,68,.binary .ne (.reg 69) (.reg 71)⟩]
  | 72 => [⟨3,77,.binary .mul (.literal 2) (.reg 78)⟩,
          ⟨4,74,.binary .ne (.reg 75) (.reg 77)⟩]
  | 84 => [⟨2,469,.constant 0⟩]
  | 97 => [⟨0,472,.constant 1⟩,
          ⟨1,473,.constant 1⟩]
  | 107 => [⟨0,472,.constant 0⟩,
          ⟨1,473,.constant 0⟩]
  | 108 => [⟨0,472,.constant 0⟩,
          ⟨1,473,.constant 0⟩]
  | 112 => [⟨3,130,.constant 0⟩,
          ⟨4,131,.binary .lt (.reg 130) (.literal 4)⟩]
  | 123 => [⟨8,150,.binary .mul (.literal 2) (.reg 151)⟩]
  | 127 => [⟨0,471,.constant 1⟩,
          ⟨9,159,.binary .mul (.literal 2) (.reg 160)⟩]
  | 134 => [⟨0,471,.constant 0⟩]
  | 137 => [⟨0,471,.constant 0⟩]
  | 141 => [⟨5,173,.binary .mul (.literal 2) (.reg 174)⟩]
  | 149 => [⟨2,468,.constant 1⟩]
  | 162 => [⟨0,468,.constant 0⟩]
  | 173 => [⟨2,467,.constant 1⟩]
  | 183 => [⟨0,467,.constant 0⟩]
  | 185 => [⟨0,465,.constant 1⟩,
          ⟨1,466,.constant 1⟩]
  | 194 => [⟨18,254,.binary .mul (.literal 2) (.reg 255)⟩]
  | 196 => [⟨9,259,.binary .mul (.literal 2) (.reg 260)⟩]
  | 197 => [⟨0,465,.constant 0⟩,
          ⟨1,466,.constant 0⟩]
  | 199 => [⟨0,464,.constant 0⟩]
  | 204 => [⟨2,464,.constant 1⟩]
  | 209 => [⟨0,465,.constant 0⟩,
          ⟨1,466,.constant 0⟩]
  | 219 => [⟨2,470,.constant 1⟩]
  | 229 => [⟨0,470,.constant 0⟩]
  | 231 => [⟨14,468,.constant 0⟩,
          ⟨17,467,.constant 0⟩,
          ⟨20,464,.constant 0⟩,
          ⟨23,470,.constant 0⟩]
  | 237 => [⟨3,315,.binary .gt (.reg 316) (.literal 0)⟩]
  | 240 => [⟨12,322,.binary .mul (.literal 2) (.reg 323)⟩,
          ⟨13,321,.binary .add (.reg 322) (.literal 2)⟩]
  | 305 => [⟨0,470,.constant 0⟩,
          ⟨1,464,.constant 0⟩,
          ⟨2,467,.constant 0⟩]
  | 312 => [⟨0,468,.constant 0⟩]
  | _ => []

def fused : Nat → List Write
  | 0 => [⟨113,625,.constant 0⟩,
          ⟨114,624,.constant 0⟩,
          ⟨115,623,.constant 0⟩,
          ⟨116,622,.constant 0⟩,
          ⟨117,629,.constant 0⟩,
          ⟨118,628,.constant 0⟩,
          ⟨119,627,.constant 0⟩,
          ⟨120,626,.constant 0⟩,
          ⟨121,632,.constant 0⟩,
          ⟨122,631,.constant 0⟩,
          ⟨123,630,.constant 0⟩,
          ⟨124,625,.constant 1⟩]
  | 73 => [⟨0,632,.constant 1⟩]
  | 79 => [⟨0,632,.constant 0⟩]
  | 80 => [⟨0,632,.constant 0⟩]
  | 89 => [⟨0,624,.constant 1⟩,
          ⟨3,625,.constant 0⟩]
  | 93 => [⟨4,107,.binary .mul (.literal 2) (.reg 108)⟩,
          ⟨5,106,.binary .add (.reg 107) (.literal 1)⟩,
          ⟨6,100,.binary .ne (.reg 101) (.reg 106)⟩]
  | 101 => [⟨0,630,.constant 1⟩,
          ⟨1,631,.constant 1⟩]
  | 107 => [⟨3,115,.binary .mul (.literal 2) (.reg 116)⟩,
          ⟨4,109,.binary .ne (.reg 110) (.reg 115)⟩]
  | 117 => [⟨0,630,.constant 0⟩,
          ⟨1,631,.constant 0⟩]
  | 120 => [⟨0,630,.constant 0⟩,
          ⟨1,631,.constant 0⟩]
  | 122 => [⟨2,117,.binary .ne (.reg 118) (.reg 123)⟩]
  | 129 => [⟨0,624,.constant 0⟩]
  | 159 => [⟨3,196,.binary .mul (.literal 2) (.reg 197)⟩]
  | 193 => [⟨5,290,.binary .mul (.literal 2) (.reg 291)⟩]
  | 200 => [⟨4,306,.binary .mul (.literal 2) (.reg 307)⟩]
  | 217 => [⟨2,623,.constant 1⟩]
  | 232 => [⟨0,623,.constant 0⟩]
  | 240 => [⟨2,622,.constant 1⟩]
  | 256 => [⟨0,622,.constant 0⟩]
  | 272 => [⟨2,629,.constant 1⟩]
  | 274 => [⟨5,377,.binary .mul (.literal 2) (.reg 378)⟩,
          ⟨6,376,.binary .add (.reg 377) (.literal 2)⟩,
          ⟨9,375,.binary .add (.reg 376) (.reg 379)⟩,
          ⟨24,629,.constant 0⟩]
  | 282 => [⟨0,629,.constant 0⟩]
  | 284 => [⟨2,628,.constant 1⟩]
  | 286 => [⟨5,393,.binary .mul (.reg 394) (.reg 395)⟩,
          ⟨8,624,.constant 0⟩]
  | 290 => [⟨13,405,.binary .mul (.literal 2) (.reg 406)⟩,
          ⟨18,408,.binary .mul (.literal 2) (.reg 409)⟩,
          ⟨19,407,.binary .add (.reg 408) (.literal 2)⟩,
          ⟨25,623,.constant 0⟩,
          ⟨26,627,.constant 1⟩]
  | 295 => [⟨0,628,.constant 0⟩]
  | 299 => [⟨2,622,.constant 0⟩,
          ⟨3,626,.constant 1⟩]
  | 307 => [⟨1,628,.constant 0⟩,
          ⟨3,627,.constant 0⟩,
          ⟨4,626,.constant 0⟩]
  | 309 => [⟨0,626,.constant 0⟩,
          ⟨1,627,.constant 0⟩]
  | 342 => [⟨11,473,.binary .mul (.literal 2) (.reg 474)⟩,
          ⟨12,471,.binary .add (.reg 472) (.reg 473)⟩]
  | 358 => [⟨8,510,.binary .mul (.literal 2) (.reg 511)⟩]
  | 359 => [⟨8,487,.binary .mul (.literal 2) (.reg 488)⟩]
  | 423 => [⟨0,628,.constant 0⟩,
          ⟨1,629,.constant 0⟩,
          ⟨2,622,.constant 0⟩,
          ⟨3,623,.constant 0⟩]
  | 428 => [⟨0,624,.constant 0⟩]
  | _ => []

def prefixed : Nat → List Write
  | 0 => [⟨157,784,.constant 0⟩,
          ⟨158,783,.constant 0⟩,
          ⟨159,782,.constant 0⟩,
          ⟨160,781,.constant 0⟩,
          ⟨161,780,.constant 0⟩,
          ⟨162,779,.constant 0⟩,
          ⟨163,797,.constant 0⟩,
          ⟨164,778,.constant 0⟩,
          ⟨165,789,.constant 0⟩,
          ⟨166,796,.constant 0⟩,
          ⟨167,795,.constant 0⟩,
          ⟨168,794,.constant 0⟩,
          ⟨169,791,.constant 0⟩,
          ⟨170,790,.constant 0⟩,
          ⟨171,787,.constant 0⟩,
          ⟨172,788,.constant 0⟩,
          ⟨173,786,.constant 0⟩,
          ⟨174,785,.constant 0⟩,
          ⟨175,800,.constant 0⟩,
          ⟨176,799,.constant 0⟩,
          ⟨177,798,.constant 0⟩,
          ⟨178,793,.constant 0⟩,
          ⟨179,792,.constant 0⟩,
          ⟨180,784,.constant 1⟩]
  | 57 => [⟨0,800,.constant 1⟩]
  | 63 => [⟨0,800,.constant 0⟩]
  | 64 => [⟨0,800,.constant 0⟩]
  | 71 => [⟨7,82,.binary .eq (.reg 81) (.literal 0)⟩]
  | 74 => [⟨0,79,.binary .div (.reg 80) (.reg 81)⟩]
  | 114 => [⟨0,783,.constant 1⟩]
  | 129 => [⟨2,784,.constant 0⟩]
  | 146 => [⟨0,798,.constant 1⟩,
          ⟨1,799,.constant 1⟩]
  | 148 => [⟨0,783,.constant 0⟩]
  | 157 => [⟨0,798,.constant 0⟩,
          ⟨1,799,.constant 0⟩]
  | 158 => [⟨0,798,.constant 0⟩,
          ⟨1,799,.constant 0⟩]
  | 183 => [⟨3,216,.binary .mul (.literal 2) (.reg 217)⟩]
  | 217 => [⟨5,310,.binary .mul (.literal 2) (.reg 311)⟩]
  | 224 => [⟨4,326,.binary .mul (.literal 2) (.reg 327)⟩]
  | 241 => [⟨2,782,.constant 1⟩]
  | 256 => [⟨0,782,.constant 0⟩]
  | 264 => [⟨2,781,.constant 1⟩]
  | 280 => [⟨0,781,.constant 0⟩]
  | 286 => [⟨2,780,.constant 1⟩]
  | 296 => [⟨0,780,.constant 0⟩]
  | 300 => [⟨2,779,.constant 1⟩]
  | 311 => [⟨0,779,.constant 0⟩]
  | 318 => [⟨2,797,.constant 1⟩]
  | 329 => [⟨2,779,.constant 0⟩,
          ⟨5,797,.constant 0⟩]
  | 331 => [⟨0,797,.constant 0⟩]
  | 335 => [⟨2,778,.constant 1⟩]
  | 337 => [⟨5,438,.binary .mul (.literal 2) (.reg 439)⟩,
          ⟨6,437,.binary .add (.reg 438) (.literal 1)⟩,
          ⟨9,436,.binary .add (.reg 437) (.reg 440)⟩,
          ⟨15,441,.binary .mul (.reg 442) (.reg 443)⟩]
  | 345 => [⟨0,778,.constant 0⟩]
  | 347 => [⟨0,789,.constant 1⟩]
  | 349 => [⟨8,780,.constant 0⟩,
          ⟨9,788,.constant 1⟩]
  | 360 => [⟨2,778,.constant 0⟩,
          ⟨5,789,.constant 0⟩,
          ⟨7,788,.constant 0⟩]
  | 361 => [⟨2,796,.constant 1⟩]
  | 364 => [⟨0,787,.constant 1⟩,
          ⟨1,788,.constant 0⟩,
          ⟨4,783,.constant 0⟩]
  | 369 => [⟨13,565,.binary .mul (.literal 2) (.reg 566)⟩,
          ⟨18,568,.binary .mul (.literal 2) (.reg 569)⟩,
          ⟨19,567,.binary .add (.reg 568) (.literal 1)⟩,
          ⟨25,782,.constant 0⟩,
          ⟨26,786,.constant 1⟩]
  | 378 => [⟨0,796,.constant 0⟩]
  | 382 => [⟨2,781,.constant 0⟩,
          ⟨3,785,.constant 1⟩]
  | 385 => [⟨0,789,.constant 0⟩]
  | 395 => [⟨1,787,.constant 0⟩,
          ⟨3,786,.constant 0⟩,
          ⟨4,785,.constant 0⟩]
  | 398 => [⟨0,785,.constant 0⟩,
          ⟨1,786,.constant 0⟩]
  | 403 => [⟨2,795,.constant 1⟩]
  | 420 => [⟨0,794,.constant 1⟩]
  | 421 => [⟨0,795,.constant 0⟩]
  | 427 => [⟨0,480,.binary .sub (.reg 481) (.literal 1)⟩]
  | 433 => [⟨0,787,.constant 0⟩]
  | 439 => [⟨5,796,.constant 0⟩,
          ⟨8,795,.constant 0⟩]
  | 454 => [⟨0,791,.constant 1⟩]
  | 464 => [⟨11,629,.binary .mul (.literal 2) (.reg 630)⟩,
          ⟨12,627,.binary .add (.reg 628) (.reg 629)⟩]
  | 469 => [⟨0,792,.constant 1⟩,
          ⟨1,793,.constant 1⟩]
  | 483 => [⟨0,790,.constant 1⟩]
  | 492 => [⟨0,790,.constant 0⟩]
  | 493 => [⟨0,792,.constant 0⟩,
          ⟨1,793,.constant 0⟩]
  | 494 => [⟨0,792,.constant 0⟩,
          ⟨1,793,.constant 0⟩]
  | 498 => [⟨0,790,.constant 0⟩,
          ⟨3,791,.constant 0⟩]
  | 501 => [⟨8,662,.binary .mul (.literal 2) (.reg 663)⟩]
  | 502 => [⟨8,643,.binary .mul (.literal 2) (.reg 644)⟩]
  | 507 => [⟨1,794,.constant 0⟩]
  | 508 => [⟨0,794,.constant 0⟩]
  | 516 => [⟨5,789,.constant 1⟩,
          ⟨7,791,.constant 0⟩,
          ⟨8,794,.constant 0⟩,
          ⟨9,795,.constant 0⟩,
          ⟨10,796,.constant 0⟩]
  | 572 => [⟨0,787,.constant 0⟩,
          ⟨1,789,.constant 0⟩,
          ⟨2,778,.constant 0⟩,
          ⟨3,797,.constant 0⟩,
          ⟨4,779,.constant 0⟩,
          ⟨5,780,.constant 0⟩,
          ⟨6,781,.constant 0⟩,
          ⟨7,782,.constant 0⟩]
  | 579 => [⟨0,783,.constant 0⟩]
  | _ => []

def relation : Nat → List Write
  | 0 => [⟨38,147,.constant 0⟩,
          ⟨39,149,.constant 0⟩,
          ⟨40,148,.constant 0⟩]
  | 4 => [⟨2,12,.constant 0⟩,
          ⟨4,14,.binary .lt (.reg 12) (.reg 13)⟩]
  | 34 => [⟨2,36,.binary .ne (.reg 37) (.reg 39)⟩]
  | 40 => [⟨2,40,.binary .ne (.reg 41) (.reg 43)⟩]
  | 63 => [⟨0,149,.constant 1⟩]
  | 77 => [⟨0,149,.constant 0⟩]
  | 79 => [⟨0,149,.constant 0⟩]
  | 80 => [⟨0,149,.constant 0⟩]
  | 82 => [⟨2,148,.constant 1⟩]
  | 98 => [⟨0,148,.constant 0⟩]
  | 117 => [⟨2,148,.constant 0⟩,
          ⟨3,147,.constant 1⟩]
  | 120 => [⟨1,147,.constant 0⟩]
  | 122 => [⟨0,147,.constant 0⟩]
  | 126 => [⟨0,148,.constant 0⟩]
  | _ => []

def accumulator : Nat → List Write
  | 0 => [⟨10,56,.constant 0⟩]
  | 10 => [⟨2,56,.constant 1⟩]
  | 13 => [⟨10,56,.constant 0⟩]
  | 21 => [⟨0,56,.constant 0⟩]
  | 30 => [⟨3,56,.constant 0⟩]
  | _ => []

def monomial : Nat → List Write
  | 17 => [⟨2,26,.binary .ne (.reg 27) (.reg 29)⟩]
  | 22 => [⟨2,30,.binary .ne (.reg 31) (.reg 33)⟩]
  | 29 => [⟨2,34,.binary .ne (.reg 35) (.reg 37)⟩]
  | _ => []

def prefixMono : Nat → List Write
  | 0 => [⟨46,243,.constant 0⟩]
  | 5 => [⟨2,11,.binary .ne (.reg 12) (.reg 14)⟩]
  | 11 => [⟨2,15,.binary .ne (.reg 16) (.reg 18)⟩]
  | 17 => [⟨3,28,.constant 0⟩,
          ⟨5,30,.binary .lt (.reg 28) (.reg 29)⟩]
  | 21 => [⟨3,33,.constant 0⟩,
          ⟨5,35,.binary .lt (.reg 33) (.reg 34)⟩]
  | 25 => [⟨5,40,.constant 0⟩,
          ⟨7,42,.binary .lt (.reg 40) (.reg 41)⟩]
  | 45 => [⟨2,54,.binary .ne (.reg 55) (.reg 57)⟩]
  | 54 => [⟨2,58,.binary .ne (.reg 59) (.reg 61)⟩]
  | 71 => [⟨2,62,.binary .ne (.reg 63) (.reg 67)⟩]
  | 88 => [⟨5,68,.binary .ne (.reg 69) (.reg 78)⟩]
  | 121 => [⟨6,157,.binary .add (.reg 158) (.reg 159)⟩]
  | 136 => [⟨0,243,.constant 1⟩]
  | 147 => [⟨0,243,.constant 0⟩]
  | 148 => [⟨0,243,.constant 0⟩]
  | _ => []

def pair : Nat → List Write
  | 7 => [⟨15,23,.binary .lt (.reg 22) (.literal 2)⟩]
  | 40 => [⟨3,55,.constant 0⟩,
          ⟨4,56,.binary .lt (.reg 55) (.literal 2)⟩]
  | 44 => [⟨4,58,.constant 1⟩,
          ⟨5,59,.binary .lt (.reg 58) (.literal 2)⟩]
  | _ => []

def batchPair : Nat → List Write
  | 27 => [⟨0,30,.constant 2⟩]
  | 30 => [⟨4,35,.binary .mul (.literal 2) (.reg 36)⟩,
          ⟨7,34,.binary .add (.reg 35) (.reg 37)⟩]
  | 32 => [⟨0,30,.binary .mul (.literal 2) (.reg 32)⟩]
  | 38 => [⟨1,42,.binary .add (.reg 43) (.reg 44)⟩,
          ⟨7,49,.binary .shl (.literal 1) (.reg 50)⟩,
          ⟨10,48,.binary .mul (.reg 49) (.reg 51)⟩,
          ⟨11,52,.binary .eq (.literal 2) (.literal 0)⟩]
  | 40 => [⟨0,47,.binary .div (.reg 48) (.literal 2)⟩]
  | 46 => [⟨6,61,.binary .eq (.reg 60) (.literal 0)⟩]
  | 49 => [⟨0,58,.binary .rem (.reg 59) (.reg 60)⟩,
          ⟨1,57,.binary .ne (.reg 58) (.literal 0)⟩]
  | 71 => [⟨2,77,.binary .ne (.reg 78) (.reg 83)⟩]
  | 73 => [⟨6,145,.binary .add (.reg 146) (.reg 147)⟩,
          ⟨18,154,.binary .shl (.literal 1) (.reg 155)⟩,
          ⟨19,152,.binary .mul (.reg 153) (.reg 154)⟩]
  | 85 => [⟨2,84,.binary .ne (.reg 85) (.reg 90)⟩]
  | _ => []

def batchSingle : Nat → List Write
  | 27 => [⟨0,29,.constant 1⟩]
  | 30 => [⟨5,32,.binary .add (.reg 33) (.reg 34)⟩]
  | 38 => [⟨1,39,.binary .add (.reg 40) (.reg 41)⟩]
  | 53 => [⟨2,53,.binary .ne (.reg 54) (.reg 59)⟩]
  | 55 => [⟨6,119,.binary .add (.reg 120) (.reg 121)⟩,
          ⟨18,128,.binary .shl (.literal 1) (.reg 129)⟩,
          ⟨19,126,.binary .mul (.reg 127) (.reg 128)⟩]
  | 67 => [⟨2,60,.binary .ne (.reg 61) (.reg 66)⟩]
  | _ => []

def key : Nat → List Write
  | 0 => [⟨95,397,.constant 0⟩,
          ⟨96,401,.constant 0⟩,
          ⟨97,396,.constant 0⟩,
          ⟨98,395,.constant 0⟩,
          ⟨99,400,.constant 0⟩,
          ⟨100,399,.constant 0⟩,
          ⟨101,398,.constant 0⟩,
          ⟨102,394,.constant 0⟩]
  | 51 => [⟨2,64,.binary .ne (.reg 65) (.reg 67)⟩]
  | 99 => [⟨2,397,.constant 1⟩]
  | 109 => [⟨0,397,.constant 0⟩]
  | 134 => [⟨0,401,.constant 1⟩]
  | 141 => [⟨0,401,.constant 0⟩]
  | 144 => [⟨0,401,.constant 0⟩]
  | 158 => [⟨2,396,.constant 1⟩]
  | 171 => [⟨0,396,.constant 0⟩]
  | 180 => [⟨2,395,.constant 1⟩]
  | 190 => [⟨0,395,.constant 0⟩]
  | 200 => [⟨2,394,.constant 1⟩]
  | 211 => [⟨0,394,.constant 0⟩]
  | 247 => [⟨11,397,.constant 0⟩]
  | 249 => [⟨0,400,.constant 1⟩,
          ⟨2,396,.constant 0⟩,
          ⟨3,399,.constant 1⟩,
          ⟨6,395,.constant 0⟩,
          ⟨7,398,.constant 1⟩,
          ⟨11,394,.constant 0⟩]
  | 252 => [⟨0,400,.constant 0⟩,
          ⟨1,399,.constant 0⟩,
          ⟨2,398,.constant 0⟩]
  | 255 => [⟨0,398,.constant 0⟩,
          ⟨1,399,.constant 0⟩,
          ⟨2,400,.constant 0⟩]
  | 265 => [⟨3,315,.binary .gt (.reg 316) (.literal 0)⟩]
  | 268 => [⟨11,321,.binary .add (.reg 322) (.literal 1)⟩]
  | 307 => [⟨0,394,.constant 0⟩]
  | 309 => [⟨0,395,.constant 0⟩]
  | 310 => [⟨0,396,.constant 0⟩]
  | 313 => [⟨0,397,.constant 0⟩]
  | _ => []

def keyBatch : Nat → List Write
  | 0 => [⟨115,587,.constant 0⟩,
          ⟨116,579,.constant 0⟩,
          ⟨117,578,.constant 0⟩,
          ⟨118,577,.constant 0⟩,
          ⟨119,586,.constant 0⟩,
          ⟨120,584,.constant 0⟩,
          ⟨121,585,.constant 0⟩,
          ⟨122,582,.constant 0⟩,
          ⟨123,583,.constant 0⟩,
          ⟨124,581,.constant 0⟩,
          ⟨125,580,.constant 0⟩]
  | 7 => [⟨2,12,.binary .ne (.reg 13) (.reg 15)⟩]
  | 14 => [⟨2,16,.binary .ne (.reg 17) (.reg 19)⟩]
  | 18 => [⟨2,20,.binary .ne (.reg 21) (.reg 23)⟩]
  | 22 => [⟨2,24,.binary .ne (.reg 25) (.reg 27)⟩]
  | 26 => [⟨2,28,.binary .ne (.reg 29) (.reg 31)⟩]
  | 30 => [⟨2,32,.binary .ne (.reg 33) (.reg 35)⟩]
  | 104 => [⟨2,587,.constant 1⟩]
  | 107 => [⟨23,587,.constant 0⟩]
  | 118 => [⟨0,587,.constant 0⟩]
  | 131 => [⟨2,579,.constant 1⟩]
  | 133 => [⟨3,134,.binary .add (.reg 135) (.literal 1)⟩,
          ⟨4,128,.binary .ne (.reg 129) (.reg 134)⟩]
  | 147 => [⟨0,579,.constant 0⟩]
  | 149 => [⟨2,136,.binary .ne (.reg 137) (.reg 142)⟩]
  | 157 => [⟨2,143,.binary .ne (.reg 144) (.reg 149)⟩]
  | 176 => [⟨2,282,.binary .ne (.reg 283) (.reg 285)⟩]
  | 184 => [⟨2,286,.binary .ne (.reg 287) (.reg 289)⟩]
  | 204 => [⟨2,299,.binary .ne (.reg 300) (.reg 302)⟩]
  | 268 => [⟨2,578,.constant 1⟩]
  | 283 => [⟨0,578,.constant 0⟩]
  | 291 => [⟨2,577,.constant 1⟩]
  | 308 => [⟨0,577,.constant 0⟩]
  | 313 => [⟨2,586,.constant 1⟩]
  | 318 => [⟨4,450,.binary .add (.reg 451) (.literal 1)⟩,
          ⟨7,449,.binary .add (.reg 450) (.reg 452)⟩,
          ⟨14,579,.constant 0⟩,
          ⟨15,585,.constant 1⟩]
  | 322 => [⟨1,585,.constant 0⟩]
  | 326 => [⟨0,584,.constant 1⟩,
          ⟨1,585,.constant 0⟩,
          ⟨8,586,.constant 0⟩,
          ⟨9,583,.constant 1⟩]
  | 328 => [⟨0,586,.constant 0⟩]
  | 331 => [⟨1,583,.constant 0⟩]
  | 335 => [⟨0,582,.constant 1⟩,
          ⟨1,583,.constant 0⟩,
          ⟨13,475,.binary .add (.reg 476) (.literal 1)⟩,
          ⟨19,578,.constant 0⟩,
          ⟨20,581,.constant 1⟩]
  | 343 => [⟨2,577,.constant 0⟩,
          ⟨3,580,.constant 1⟩]
  | 347 => [⟨2,584,.constant 0⟩,
          ⟨5,582,.constant 0⟩,
          ⟨7,581,.constant 0⟩,
          ⟨8,580,.constant 0⟩]
  | 350 => [⟨0,580,.constant 0⟩,
          ⟨1,581,.constant 0⟩]
  | 364 => [⟨0,582,.constant 0⟩,
          ⟨1,584,.constant 0⟩]
  | 392 => [⟨0,582,.constant 0⟩,
          ⟨1,584,.constant 0⟩,
          ⟨2,586,.constant 0⟩,
          ⟨3,577,.constant 0⟩,
          ⟨4,578,.constant 0⟩]
  | 394 => [⟨0,579,.constant 0⟩,
          ⟨1,587,.constant 0⟩]
  | _ => []

def stacked : Nat → List Write
  | 0 => [⟨14,73,.constant 0⟩]
  | 12 => [⟨16,27,.binary .add (.reg 28) (.reg 29)⟩]
  | 38 => [⟨6,73,.constant 1⟩]
  | 40 => [⟨1,73,.constant 0⟩]
  | 43 => [⟨0,73,.constant 0⟩]
  | _ => []

def algebra : Nat → List Write
  | 0 => [⟨58,376,.constant 0⟩,
          ⟨59,381,.constant 0⟩,
          ⟨60,380,.constant 0⟩,
          ⟨61,379,.constant 0⟩,
          ⟨62,378,.constant 0⟩,
          ⟨63,377,.constant 0⟩]
  | 6 => [⟨0,377,.constant 1⟩]
  | 17 => [⟨0,377,.constant 0⟩]
  | 22 => [⟨0,377,.constant 0⟩]
  | 65 => [⟨0,53,.binary .ne (.reg 54) (.literal 1)⟩]
  | 107 => [⟨0,376,.constant 1⟩]
  | 114 => [⟨2,376,.constant 0⟩]
  | 116 => [⟨0,160,.binary .ne (.reg 161) (.reg 163)⟩]
  | 126 => [⟨0,165,.binary .ne (.reg 166) (.reg 168)⟩]
  | 131 => [⟨4,381,.constant 1⟩,
          ⟨7,380,.constant 1⟩]
  | 134 => [⟨0,376,.constant 0⟩]
  | 143 => [⟨2,376,.constant 0⟩]
  | 158 => [⟨7,274,.constant 0⟩,
          ⟨9,276,.binary .lt (.reg 274) (.reg 275)⟩]
  | 161 => [⟨2,236,.binary .ne (.reg 237) (.reg 239)⟩]
  | 179 => [⟨0,380,.constant 0⟩]
  | 185 => [⟨0,381,.constant 0⟩]
  | 231 => [⟨2,379,.constant 1⟩]
  | 237 => [⟨2,351,.binary .lt (.reg 347) (.reg 350)⟩]
  | 240 => [⟨7,379,.constant 0⟩,
          ⟨8,378,.constant 1⟩]
  | 241 => [⟨0,379,.constant 0⟩]
  | 246 => [⟨1,378,.constant 0⟩]
  | 248 => [⟨0,378,.constant 0⟩]
  | 252 => [⟨2,381,.constant 0⟩,
          ⟨5,380,.constant 0⟩,
          ⟨11,379,.constant 0⟩]
  | 258 => [⟨0,380,.constant 0⟩,
          ⟨1,381,.constant 0⟩,
          ⟨2,376,.constant 0⟩]
  | _ => []

def stackedAlgebra : Nat → List Write
  | 0 => [⟨58,376,.constant 0⟩,
          ⟨59,381,.constant 0⟩,
          ⟨60,380,.constant 0⟩,
          ⟨61,379,.constant 0⟩,
          ⟨62,378,.constant 0⟩,
          ⟨63,377,.constant 0⟩]
  | 6 => [⟨0,377,.constant 1⟩]
  | 17 => [⟨0,377,.constant 0⟩]
  | 22 => [⟨0,377,.constant 0⟩]
  | 65 => [⟨0,53,.binary .ne (.reg 54) (.literal 1)⟩]
  | 107 => [⟨0,376,.constant 1⟩]
  | 114 => [⟨2,376,.constant 0⟩]
  | 116 => [⟨0,160,.binary .ne (.reg 161) (.reg 163)⟩]
  | 126 => [⟨0,165,.binary .ne (.reg 166) (.reg 168)⟩]
  | 131 => [⟨4,381,.constant 1⟩,
          ⟨7,380,.constant 1⟩]
  | 134 => [⟨0,376,.constant 0⟩]
  | 143 => [⟨2,376,.constant 0⟩]
  | 158 => [⟨7,274,.constant 0⟩,
          ⟨9,276,.binary .lt (.reg 274) (.reg 275)⟩]
  | 161 => [⟨2,236,.binary .ne (.reg 237) (.reg 239)⟩]
  | 179 => [⟨0,380,.constant 0⟩]
  | 185 => [⟨0,381,.constant 0⟩]
  | 231 => [⟨2,379,.constant 1⟩]
  | 237 => [⟨2,351,.binary .lt (.reg 347) (.reg 350)⟩]
  | 240 => [⟨7,379,.constant 0⟩,
          ⟨8,378,.constant 1⟩]
  | 241 => [⟨0,379,.constant 0⟩]
  | 246 => [⟨1,378,.constant 0⟩]
  | 248 => [⟨0,378,.constant 0⟩]
  | 252 => [⟨2,381,.constant 0⟩,
          ⟨5,380,.constant 0⟩,
          ⟨11,379,.constant 0⟩]
  | 258 => [⟨0,380,.constant 0⟩,
          ⟨1,381,.constant 0⟩,
          ⟨2,376,.constant 0⟩]
  | _ => []

def packedRounds : Nat → List Write
  | 0 => [⟨11,43,.constant 0⟩,
          ⟨12,42,.constant 0⟩,
          ⟨13,43,.constant 1⟩]
  | 27 => [⟨0,42,.constant 1⟩]
  | 30 => [⟨2,43,.constant 0⟩,
          ⟨4,42,.constant 0⟩]
  | 32 => [⟨0,42,.constant 0⟩]
  | _ => []

def packedVisits : Nat → List Write
  | 0 => [⟨17,83,.constant 0⟩,
          ⟨18,82,.constant 0⟩,
          ⟨19,83,.constant 1⟩]
  | 5 => [⟨1,9,.constant 0⟩]
  | 11 => [⟨0,10,.binary .lt (.reg 11) (.reg 12)⟩]
  | 13 => [⟨4,17,.binary .lt (.reg 15) (.reg 16)⟩]
  | 14 => [⟨4,83,.constant 0⟩]
  | 37 => [⟨0,83,.constant 1⟩]
  | 43 => [⟨2,82,.constant 1⟩]
  | 53 => [⟨0,82,.constant 0⟩]
  | 58 => [⟨4,82,.constant 0⟩]
  | 61 => [⟨0,9,.binary .add (.reg 9) (.literal 1)⟩,
          ⟨1,82,.constant 0⟩]
  | _ => []

def round : Nat → List Write
  | 0 => [⟨8,4,.constant 0⟩]
  | 1 => [⟨5,5,.binary .lt (.reg 6) (.reg 7)⟩]
  | 2 => [⟨7,12,.binary .mul (.literal 2) (.reg 13)⟩,
          ⟨9,15,.binary .lt (.reg 12) (.reg 14)⟩]
  | 5 => [⟨6,18,.binary .mul (.literal 2) (.reg 19)⟩,
          ⟨7,17,.binary .add (.reg 18) (.literal 1)⟩,
          ⟨9,21,.binary .lt (.reg 17) (.reg 20)⟩]
  | 9 => [⟨5,25,.binary .lt (.reg 23) (.reg 24)⟩]
  | 14 => [⟨0,4,.binary .add (.reg 4) (.literal 1)⟩]
  | _ => []

def zeroRounds : Nat → List Write
  | 0 => [⟨24,102,.constant 0⟩,
          ⟨25,101,.constant 0⟩]
  | 29 => [⟨4,102,.constant 1⟩]
  | 61 => [⟨2,101,.constant 1⟩]
  | 63 => [⟨0,102,.constant 0⟩]
  | 73 => [⟨0,101,.constant 0⟩]
  | 80 => [⟨1,102,.constant 0⟩]
  | 82 => [⟨4,101,.constant 0⟩]
  | 84 => [⟨9,101,.constant 0⟩]
  | 87 => [⟨0,102,.constant 0⟩]
  | _ => []

def checks : Nat → List Write
  | 0 => [⟨12,58,.constant 0⟩]
  | 4 => [⟨1,10,.constant 0⟩]
  | 7 => [⟨0,11,.binary .lt (.reg 12) (.reg 13)⟩]
  | 15 => [⟨2,58,.constant 1⟩]
  | 18 => [⟨14,39,.binary .lt (.reg 37) (.reg 38)⟩]
  | 27 => [⟨0,58,.constant 0⟩]
  | 41 => [⟨4,58,.constant 0⟩]
  | 44 => [⟨0,10,.binary .add (.reg 10) (.literal 1)⟩]
  | 50 => [⟨0,58,.constant 0⟩]
  | _ => []

def batchFold : Nat → List Write
  | 31 => [⟨9,55,.binary .sub (.reg 56) (.reg 57)⟩]
  | _ => []

def liftChecks : Nat → List Write
  | 0 => [⟨59,972,.constant 0⟩,
          ⟨60,976,.constant 0⟩,
          ⟨61,975,.constant 0⟩,
          ⟨62,974,.constant 0⟩,
          ⟨63,973,.constant 0⟩,
          ⟨64,972,.constant 1⟩]
  | 33 => [⟨0,44,.binary .add (.reg 45) (.literal 1)⟩]
  | 36 => [⟨3,51,.binary .shl (.literal 1) (.reg 52)⟩]
  | 65 => [⟨2,89,.binary .ne (.reg 90) (.reg 92)⟩]
  | 94 => [⟨1,103,.binary .ne (.reg 104) (.reg 109)⟩]
  | 130 => [⟨3,235,.binary .shl (.literal 1) (.reg 236)⟩]
  | 150 => [⟨0,976,.constant 1⟩]
  | 151 => [⟨2,250,.binary .ne (.reg 251) (.reg 253)⟩]
  | 161 => [⟨2,255,.binary .ne (.reg 256) (.reg 258)⟩]
  | 201 => [⟨2,975,.constant 1⟩]
  | 203 => [⟨2,975,.constant 0⟩]
  | 207 => [⟨0,974,.constant 1⟩]
  | 212 => [⟨0,975,.constant 0⟩]
  | 219 => [⟨0,976,.constant 0⟩]
  | 223 => [⟨8,974,.constant 0⟩]
  | 236 => [⟨0,974,.constant 0⟩]
  | 238 => [⟨5,471,.binary .sub (.reg 472) (.literal 1)⟩]
  | 242 => [⟨5,480,.binary .sub (.reg 481) (.reg 482)⟩,
          ⟨9,483,.binary .shl (.literal 1) (.reg 484)⟩,
          ⟨13,485,.binary .shl (.literal 1) (.reg 486)⟩]
  | 255 => [⟨17,880,.binary .sub (.reg 881) (.literal 1)⟩]
  | 289 => [⟨4,663,.binary .shl (.literal 1) (.reg 664)⟩,
          ⟨5,662,.binary .sub (.reg 663) (.literal 1)⟩]
  | 293 => [⟨0,534,.binary .ne (.reg 535) (.reg 537)⟩]
  | 295 => [⟨4,972,.constant 0⟩,
          ⟨5,973,.constant 1⟩]
  | 300 => [⟨2,973,.constant 0⟩]
  | 305 => [⟨0,973,.constant 0⟩]
  | 350 => [⟨2,559,.binary .ne (.reg 560) (.reg 562)⟩]
  | 375 => [⟨1,976,.constant 0⟩]
  | 377 => [⟨2,589,.binary .mul (.reg 590) (.reg 592)⟩]
  | 379 => [⟨11,703,.binary .mul (.reg 704) (.reg 705)⟩,
          ⟨16,707,.binary .add (.reg 708) (.literal 1)⟩,
          ⟨19,706,.binary .mul (.reg 707) (.reg 709)⟩]
  | 380 => [⟨7,799,.binary .mul (.reg 800) (.reg 801)⟩]
  | 402 => [⟨0,974,.constant 0⟩,
          ⟨1,975,.constant 0⟩]
  | 406 => [⟨8,812,.binary .shl (.reg 813) (.reg 814)⟩,
          ⟨11,811,.binary .bor (.reg 812) (.reg 815)⟩]
  | 409 => [⟨0,976,.constant 0⟩]
  | 413 => [⟨10,823,.binary .mul (.reg 824) (.reg 825)⟩,
          ⟨13,822,.binary .band (.reg 823) (.reg 826)⟩]
  | 427 => [⟨11,836,.binary .add (.reg 837) (.reg 838)⟩]
  | 430 => [⟨11,764,.binary .add (.reg 765) (.reg 766)⟩]
  | 438 => [⟨11,771,.binary .mul (.reg 772) (.reg 773)⟩,
          ⟨16,775,.binary .add (.reg 776) (.literal 1)⟩,
          ⟨19,774,.binary .mul (.reg 775) (.reg 777)⟩]
  | 442 => [⟨8,611,.binary .shl (.reg 612) (.reg 613)⟩,
          ⟨11,610,.binary .bor (.reg 611) (.reg 614)⟩]
  | _ => []

def plainChecks : Nat → List Write
  | 0 => [⟨37,529,.constant 0⟩,
          ⟨38,532,.constant 0⟩,
          ⟨39,531,.constant 0⟩,
          ⟨40,530,.constant 0⟩,
          ⟨41,529,.constant 1⟩]
  | 16 => [⟨0,23,.binary .add (.reg 24) (.literal 1)⟩]
  | 18 => [⟨3,28,.binary .shl (.literal 1) (.reg 29)⟩]
  | 98 => [⟨2,532,.constant 1⟩]
  | 100 => [⟨2,532,.constant 0⟩]
  | 104 => [⟨0,531,.constant 1⟩]
  | 109 => [⟨0,532,.constant 0⟩]
  | 118 => [⟨8,531,.constant 0⟩]
  | 131 => [⟨0,531,.constant 0⟩]
  | 133 => [⟨5,260,.binary .sub (.reg 261) (.literal 1)⟩]
  | 137 => [⟨5,269,.binary .sub (.reg 270) (.reg 271)⟩,
          ⟨9,272,.binary .shl (.literal 1) (.reg 273)⟩,
          ⟨13,274,.binary .shl (.literal 1) (.reg 275)⟩]
  | 150 => [⟨17,453,.binary .sub (.reg 454) (.literal 1)⟩]
  | 188 => [⟨4,529,.constant 0⟩,
          ⟨5,530,.constant 1⟩]
  | 191 => [⟨2,530,.constant 0⟩]
  | 194 => [⟨0,530,.constant 0⟩]
  | 246 => [⟨0,531,.constant 0⟩,
          ⟨1,532,.constant 0⟩]
  | 248 => [⟨12,398,.binary .mul (.reg 399) (.reg 400)⟩,
          ⟨17,402,.binary .add (.reg 403) (.literal 1)⟩,
          ⟨20,401,.binary .mul (.reg 402) (.reg 404)⟩]
  | _ => []

def liftChecksOutsideFold : Nat → List Write
  | 0 => [⟨59,972,.constant 0⟩,
          ⟨60,976,.constant 0⟩,
          ⟨61,975,.constant 0⟩,
          ⟨62,974,.constant 0⟩,
          ⟨63,973,.constant 0⟩,
          ⟨64,972,.constant 1⟩]
  | 10 => [⟨2,15,.binary .ne (.reg 16) (.reg 18)⟩]
  | 15 => [⟨2,19,.binary .ne (.reg 20) (.reg 22)⟩]
  | 18 => [⟨2,23,.binary .ne (.reg 24) (.reg 26)⟩]
  | 21 => [⟨2,27,.binary .ne (.reg 28) (.reg 30)⟩]
  | 24 => [⟨2,31,.binary .ne (.reg 32) (.reg 34)⟩]
  | 27 => [⟨2,35,.binary .ne (.reg 36) (.reg 38)⟩]
  | 30 => [⟨2,39,.binary .ne (.reg 40) (.reg 42)⟩]
  | 33 => [⟨0,44,.binary .add (.reg 45) (.literal 1)⟩,
          ⟨3,43,.binary .ne (.reg 44) (.reg 47)⟩]
  | 36 => [⟨3,51,.binary .shl (.literal 1) (.reg 52)⟩,
          ⟨4,48,.binary .ne (.reg 49) (.reg 51)⟩]
  | 40 => [⟨2,56,.binary .ne (.reg 57) (.reg 59)⟩]
  | 65 => [⟨2,89,.binary .ne (.reg 90) (.reg 92)⟩]
  | 92 => [⟨0,133,.binary .ne (.reg 134) (.reg 136)⟩]
  | 94 => [⟨1,103,.binary .ne (.reg 104) (.reg 109)⟩]
  | 115 => [⟨3,184,.binary .lt (.reg 185) (.literal 2)⟩]
  | 122 => [⟨3,200,.binary .ge (.reg 201) (.literal 2)⟩]
  | 130 => [⟨3,235,.binary .shl (.literal 1) (.reg 236)⟩,
          ⟨8,238,.binary .gt (.reg 239) (.literal 0)⟩]
  | 150 => [⟨0,976,.constant 1⟩]
  | 151 => [⟨2,250,.binary .ne (.reg 251) (.reg 253)⟩]
  | 161 => [⟨2,255,.binary .ne (.reg 256) (.reg 258)⟩]
  | 176 => [⟨3,319,.binary .gt (.reg 320) (.literal 0)⟩]
  | 201 => [⟨2,975,.constant 1⟩]
  | 203 => [⟨2,975,.constant 0⟩]
  | 207 => [⟨0,974,.constant 1⟩]
  | 212 => [⟨0,975,.constant 0⟩]
  | 219 => [⟨0,976,.constant 0⟩]
  | 223 => [⟨8,974,.constant 0⟩]
  | 236 => [⟨0,974,.constant 0⟩]
  | 238 => [⟨5,471,.binary .sub (.reg 472) (.literal 1)⟩]
  | 242 => [⟨5,480,.binary .sub (.reg 481) (.reg 482)⟩,
          ⟨9,483,.binary .shl (.literal 1) (.reg 484)⟩,
          ⟨13,485,.binary .shl (.literal 1) (.reg 486)⟩]
  | 255 => [⟨17,880,.binary .sub (.reg 881) (.literal 1)⟩]
  | 289 => [⟨4,663,.binary .shl (.literal 1) (.reg 664)⟩,
          ⟨5,662,.binary .sub (.reg 663) (.literal 1)⟩]
  | 293 => [⟨0,534,.binary .ne (.reg 535) (.reg 537)⟩]
  | 295 => [⟨4,972,.constant 0⟩,
          ⟨5,973,.constant 1⟩]
  | 300 => [⟨2,973,.constant 0⟩]
  | 305 => [⟨0,973,.constant 0⟩]
  | 333 => [⟨0,934,.binary .ne (.reg 935) (.reg 937)⟩]
  | 350 => [⟨2,559,.binary .ne (.reg 560) (.reg 562)⟩]
  | 375 => [⟨1,976,.constant 0⟩]
  | 377 => [⟨2,589,.binary .mul (.reg 590) (.reg 592)⟩]
  | 379 => [⟨11,703,.binary .mul (.reg 704) (.reg 705)⟩,
          ⟨16,707,.binary .add (.reg 708) (.literal 1)⟩,
          ⟨19,706,.binary .mul (.reg 707) (.reg 709)⟩]
  | 380 => [⟨7,799,.binary .mul (.reg 800) (.reg 801)⟩]
  | 402 => [⟨0,974,.constant 0⟩,
          ⟨1,975,.constant 0⟩]
  | 406 => [⟨8,812,.binary .shl (.reg 813) (.reg 814)⟩,
          ⟨11,811,.binary .bor (.reg 812) (.reg 815)⟩]
  | 409 => [⟨0,976,.constant 0⟩]
  | 413 => [⟨10,823,.binary .mul (.reg 824) (.reg 825)⟩,
          ⟨13,822,.binary .band (.reg 823) (.reg 826)⟩]
  | 427 => [⟨11,836,.binary .add (.reg 837) (.reg 838)⟩]
  | 430 => [⟨11,764,.binary .add (.reg 765) (.reg 766)⟩]
  | 438 => [⟨11,771,.binary .mul (.reg 772) (.reg 773)⟩,
          ⟨16,775,.binary .add (.reg 776) (.literal 1)⟩,
          ⟨19,774,.binary .mul (.reg 775) (.reg 777)⟩]
  | 442 => [⟨8,611,.binary .shl (.reg 612) (.reg 613)⟩,
          ⟨11,610,.binary .bor (.reg 611) (.reg 614)⟩]
  | _ => []

def plainChecksOutsideFold : Nat → List Write
  | 0 => [⟨37,529,.constant 0⟩,
          ⟨38,532,.constant 0⟩,
          ⟨39,531,.constant 0⟩,
          ⟨40,530,.constant 0⟩,
          ⟨41,529,.constant 1⟩]
  | 9 => [⟨2,13,.binary .ne (.reg 14) (.reg 16)⟩]
  | 16 => [⟨0,23,.binary .add (.reg 24) (.literal 1)⟩,
          ⟨3,22,.binary .ne (.reg 23) (.reg 26)⟩]
  | 18 => [⟨3,28,.binary .shl (.literal 1) (.reg 29)⟩]
  | 20 => [⟨2,30,.binary .ne (.reg 31) (.reg 33)⟩]
  | 24 => [⟨2,35,.binary .ne (.reg 36) (.reg 38)⟩]
  | 28 => [⟨2,39,.binary .ne (.reg 40) (.reg 42)⟩]
  | 31 => [⟨2,43,.binary .ne (.reg 44) (.reg 46)⟩]
  | 34 => [⟨2,47,.binary .ne (.reg 48) (.reg 50)⟩]
  | 52 => [⟨0,71,.binary .ne (.reg 72) (.reg 74)⟩]
  | 98 => [⟨2,532,.constant 1⟩]
  | 100 => [⟨2,532,.constant 0⟩]
  | 104 => [⟨0,531,.constant 1⟩]
  | 109 => [⟨0,532,.constant 0⟩]
  | 118 => [⟨8,531,.constant 0⟩]
  | 131 => [⟨0,531,.constant 0⟩]
  | 133 => [⟨5,260,.binary .sub (.reg 261) (.literal 1)⟩]
  | 137 => [⟨5,269,.binary .sub (.reg 270) (.reg 271)⟩,
          ⟨9,272,.binary .shl (.literal 1) (.reg 273)⟩,
          ⟨13,274,.binary .shl (.literal 1) (.reg 275)⟩]
  | 150 => [⟨17,453,.binary .sub (.reg 454) (.literal 1)⟩]
  | 188 => [⟨4,529,.constant 0⟩,
          ⟨5,530,.constant 1⟩]
  | 191 => [⟨2,530,.constant 0⟩]
  | 194 => [⟨0,530,.constant 0⟩]
  | 212 => [⟨0,507,.binary .ne (.reg 508) (.reg 510)⟩]
  | 246 => [⟨0,531,.constant 0⟩,
          ⟨1,532,.constant 0⟩]
  | 248 => [⟨12,398,.binary .mul (.reg 399) (.reg 400)⟩,
          ⟨17,402,.binary .add (.reg 403) (.literal 1)⟩,
          ⟨20,401,.binary .mul (.reg 402) (.reg 404)⟩]
  | _ => []

def dispatch : Nat → List Write
  | 0 => [⟨76,831,.constant 0⟩]
  | 80 => [⟨9,402,.binary .sub (.reg 403) (.reg 404)⟩]
  | 140 => [⟨1,179,.constant 0⟩]
  | 172 => [⟨2,206,.binary .ne (.reg 207) (.reg 209)⟩]
  | 211 => [⟨0,179,.binary .add (.reg 179) (.literal 1)⟩]
  | 220 => [⟨1,240,.constant 0⟩]
  | 274 => [⟨0,608,.binary .ne (.reg 609) (.reg 611)⟩]
  | 340 => [⟨1,240,.binary .add (.reg 240) (.literal 1)⟩]
  | 342 => [⟨3,607,.binary .lt (.reg 605) (.reg 606)⟩]
  | 378 => [⟨1,652,.constant 0⟩]
  | 398 => [⟨3,669,.binary .lt (.reg 667) (.reg 668)⟩]
  | 406 => [⟨0,831,.constant 1⟩]
  | 423 => [⟨4,831,.constant 0⟩]
  | 428 => [⟨0,831,.constant 0⟩]
  | 443 => [⟨1,652,.binary .add (.reg 652) (.literal 1)⟩]
  | 474 => [⟨14,741,.binary .mul (.reg 742) (.reg 743)⟩,
          ⟨17,740,.binary .add (.reg 741) (.reg 744)⟩]
  | _ => []

def plainStep : Nat → List Write
  | 0 => [⟨55,356,.constant 0⟩,
          ⟨56,355,.constant 0⟩,
          ⟨57,357,.constant 0⟩,
          ⟨58,356,.constant 1⟩]
  | 31 => [⟨9,110,.binary .sub (.reg 111) (.literal 1)⟩]
  | 35 => [⟨7,114,.binary .sub (.reg 115) (.literal 1)⟩]
  | 39 => [⟨5,116,.binary .sub (.reg 117) (.reg 118)⟩,
          ⟨9,119,.binary .shl (.literal 1) (.reg 120)⟩,
          ⟨13,121,.binary .shl (.literal 1) (.reg 122)⟩,
          ⟨20,125,.binary .sub (.reg 126) (.literal 1)⟩]
  | 43 => [⟨7,130,.binary .sub (.reg 131) (.literal 1)⟩]
  | 58 => [⟨9,186,.binary .sub (.reg 187) (.literal 1)⟩,
          ⟨15,190,.binary .sub (.reg 191) (.literal 2)⟩,
          ⟨17,193,.binary .lt (.reg 190) (.reg 192)⟩]
  | 105 => [⟨3,355,.constant 1⟩]
  | 115 => [⟨2,357,.constant 1⟩]
  | 117 => [⟨2,356,.constant 0⟩,
          ⟨5,355,.constant 0⟩,
          ⟨8,357,.constant 0⟩]
  | 121 => [⟨4,306,.binary .add (.reg 307) (.literal 1)⟩,
          ⟨8,305,.binary .eq (.reg 306) (.reg 308)⟩]
  | 126 => [⟨0,357,.constant 0⟩]
  | 131 => [⟨0,355,.constant 0⟩]
  | 135 => [⟨3,357,.constant 0⟩,
          ⟨4,355,.constant 0⟩]
  | _ => []

def liftStep : Nat → List Write
  | 0 => [⟨65,479,.constant 0⟩,
          ⟨66,478,.constant 0⟩,
          ⟨67,480,.constant 0⟩,
          ⟨68,479,.constant 1⟩]
  | 31 => [⟨9,110,.binary .sub (.reg 111) (.literal 1)⟩]
  | 35 => [⟨7,114,.binary .sub (.reg 115) (.literal 1)⟩]
  | 39 => [⟨5,116,.binary .sub (.reg 117) (.reg 118)⟩,
          ⟨9,119,.binary .shl (.literal 1) (.reg 120)⟩,
          ⟨13,121,.binary .shl (.literal 1) (.reg 122)⟩,
          ⟨20,125,.binary .sub (.reg 126) (.literal 1)⟩]
  | 43 => [⟨7,130,.binary .sub (.reg 131) (.literal 1)⟩]
  | 58 => [⟨9,300,.binary .sub (.reg 301) (.literal 1)⟩,
          ⟨15,304,.binary .sub (.reg 305) (.literal 2)⟩,
          ⟨17,307,.binary .lt (.reg 304) (.reg 306)⟩]
  | 89 => [⟨0,168,.binary .ne (.reg 169) (.reg 171)⟩]
  | 108 => [⟨3,478,.constant 1⟩]
  | 122 => [⟨2,193,.binary .ne (.reg 194) (.reg 196)⟩]
  | 131 => [⟨2,480,.constant 1⟩]
  | 137 => [⟨2,479,.constant 0⟩,
          ⟨5,478,.constant 0⟩,
          ⟨8,480,.constant 0⟩]
  | 140 => [⟨2,223,.binary .mul (.reg 224) (.reg 226)⟩]
  | 143 => [⟨4,423,.binary .add (.reg 424) (.literal 1)⟩,
          ⟨8,422,.binary .eq (.reg 423) (.reg 425)⟩]
  | 149 => [⟨0,480,.constant 0⟩]
  | 156 => [⟨0,478,.constant 0⟩]
  | 162 => [⟨3,480,.constant 0⟩,
          ⟨4,478,.constant 0⟩]
  | 186 => [⟨8,245,.binary .shl (.reg 246) (.reg 247)⟩,
          ⟨11,244,.binary .bor (.reg 245) (.reg 248)⟩]
  | _ => []

def beep : Nat → List Write
  | 0 => [⟨12,174,.constant 0⟩]
  | 18 => [⟨2,36,.binary .ne (.reg 37) (.reg 39)⟩]
  | 23 => [⟨2,174,.constant 1⟩]
  | 28 => [⟨2,40,.binary .ne (.reg 41) (.reg 43)⟩]
  | 29 => [⟨2,174,.constant 0⟩]
  | 39 => [⟨2,44,.binary .ne (.reg 45) (.reg 47)⟩]
  | 44 => [⟨0,174,.constant 0⟩]
  | 64 => [⟨6,67,.binary .lt (.reg 65) (.reg 66)⟩]
  | 66 => [⟨2,68,.binary .ne (.reg 69) (.reg 71)⟩]
  | 70 => [⟨4,89,.binary .lt (.reg 87) (.reg 88)⟩]
  | _ => []

def liftStepOutsideFold : Nat → List Write
  | 0 => [⟨65,479,.constant 0⟩,
          ⟨66,478,.constant 0⟩,
          ⟨67,480,.constant 0⟩,
          ⟨68,479,.constant 1⟩]
  | 9 => [⟨2,33,.binary .ne (.reg 34) (.reg 36)⟩]
  | 16 => [⟨3,40,.binary .ge (.reg 41) (.literal 2)⟩]
  | 31 => [⟨9,110,.binary .sub (.reg 111) (.literal 1)⟩]
  | 35 => [⟨7,114,.binary .sub (.reg 115) (.literal 1)⟩]
  | 39 => [⟨5,116,.binary .sub (.reg 117) (.reg 118)⟩,
          ⟨9,119,.binary .shl (.literal 1) (.reg 120)⟩,
          ⟨13,121,.binary .shl (.literal 1) (.reg 122)⟩,
          ⟨20,125,.binary .sub (.reg 126) (.literal 1)⟩]
  | 43 => [⟨7,130,.binary .sub (.reg 131) (.literal 1)⟩]
  | 58 => [⟨9,300,.binary .sub (.reg 301) (.literal 1)⟩,
          ⟨15,304,.binary .sub (.reg 305) (.literal 2)⟩,
          ⟨17,307,.binary .lt (.reg 304) (.reg 306)⟩]
  | 89 => [⟨0,168,.binary .ne (.reg 169) (.reg 171)⟩]
  | 108 => [⟨3,478,.constant 1⟩]
  | 122 => [⟨2,193,.binary .ne (.reg 194) (.reg 196)⟩]
  | 131 => [⟨2,480,.constant 1⟩]
  | 137 => [⟨2,479,.constant 0⟩,
          ⟨5,478,.constant 0⟩,
          ⟨8,480,.constant 0⟩]
  | 140 => [⟨2,223,.binary .mul (.reg 224) (.reg 226)⟩]
  | 143 => [⟨4,423,.binary .add (.reg 424) (.literal 1)⟩,
          ⟨8,422,.binary .eq (.reg 423) (.reg 425)⟩]
  | 149 => [⟨0,480,.constant 0⟩]
  | 156 => [⟨0,478,.constant 0⟩]
  | 162 => [⟨3,480,.constant 0⟩,
          ⟨4,478,.constant 0⟩]
  | 186 => [⟨8,245,.binary .shl (.reg 246) (.reg 247)⟩,
          ⟨11,244,.binary .bor (.reg 245) (.reg 248)⟩]
  | _ => []

def plainStepOutsideFold : Nat → List Write
  | 0 => [⟨55,356,.constant 0⟩,
          ⟨56,355,.constant 0⟩,
          ⟨57,357,.constant 0⟩,
          ⟨58,356,.constant 1⟩]
  | 9 => [⟨2,33,.binary .ne (.reg 34) (.reg 36)⟩]
  | 16 => [⟨3,40,.binary .ge (.reg 41) (.literal 2)⟩]
  | 31 => [⟨9,110,.binary .sub (.reg 111) (.literal 1)⟩]
  | 35 => [⟨7,114,.binary .sub (.reg 115) (.literal 1)⟩]
  | 39 => [⟨5,116,.binary .sub (.reg 117) (.reg 118)⟩,
          ⟨9,119,.binary .shl (.literal 1) (.reg 120)⟩,
          ⟨13,121,.binary .shl (.literal 1) (.reg 122)⟩,
          ⟨20,125,.binary .sub (.reg 126) (.literal 1)⟩]
  | 43 => [⟨7,130,.binary .sub (.reg 131) (.literal 1)⟩]
  | 58 => [⟨9,186,.binary .sub (.reg 187) (.literal 1)⟩,
          ⟨15,190,.binary .sub (.reg 191) (.literal 2)⟩,
          ⟨17,193,.binary .lt (.reg 190) (.reg 192)⟩]
  | 105 => [⟨3,355,.constant 1⟩]
  | 115 => [⟨2,357,.constant 1⟩]
  | 117 => [⟨2,356,.constant 0⟩,
          ⟨5,355,.constant 0⟩,
          ⟨8,357,.constant 0⟩]
  | 121 => [⟨4,306,.binary .add (.reg 307) (.literal 1)⟩,
          ⟨8,305,.binary .eq (.reg 306) (.reg 308)⟩]
  | 126 => [⟨0,357,.constant 0⟩]
  | 131 => [⟨0,355,.constant 0⟩]
  | 135 => [⟨3,357,.constant 0⟩,
          ⟨4,355,.constant 0⟩]
  | _ => []

def profileHash : Nat → List Write
  | 0 => [⟨3,31,.constant 0⟩]
  | 6 => [⟨0,31,.constant 1⟩]
  | 12 => [⟨3,31,.constant 0⟩]
  | 29 => [⟨0,31,.constant 0⟩]
  | _ => []

def helper2 : Nat → List Write
  | 0 => [⟨56,213,.constant 0⟩,
          ⟨57,212,.constant 0⟩]
  | 31 => [⟨7,64,.constant 1⟩,
          ⟨8,65,.binary .lt (.reg 64) (.literal 4)⟩]
  | 32 => [⟨2,37,.binary .ne (.reg 38) (.reg 40)⟩]
  | 34 => [⟨8,69,.constant 3⟩,
          ⟨9,70,.binary .lt (.reg 69) (.literal 4)⟩]
  | 40 => [⟨2,45,.constant 0⟩,
          ⟨3,46,.binary .lt (.reg 45) (.literal 4)⟩]
  | 44 => [⟨1,41,.binary .ne (.reg 42) (.reg 44)⟩]
  | 58 => [⟨2,78,.binary .ne (.reg 79) (.reg 81)⟩]
  | 66 => [⟨0,212,.constant 1⟩,
          ⟨1,213,.constant 1⟩]
  | 76 => [⟨2,85,.binary .ne (.reg 86) (.reg 88)⟩]
  | 89 => [⟨0,212,.constant 0⟩,
          ⟨1,213,.constant 0⟩]
  | 102 => [⟨0,212,.constant 0⟩,
          ⟨1,213,.constant 0⟩]
  | 110 => [⟨3,123,.binary .mul (.literal 2) (.reg 124)⟩,
          ⟨4,118,.binary .ne (.reg 119) (.reg 123)⟩]
  | 115 => [⟨2,125,.binary .ne (.reg 126) (.reg 128)⟩]
  | 121 => [⟨2,129,.binary .ne (.reg 130) (.reg 132)⟩]
  | 137 => [⟨2,152,.binary .ne (.reg 153) (.reg 155)⟩]
  | 144 => [⟨2,160,.constant 2⟩,
          ⟨3,161,.binary .lt (.reg 160) (.literal 4)⟩]
  | 148 => [⟨1,156,.binary .ne (.reg 157) (.reg 159)⟩]
  | _ => []

def helper3 : Nat → List Write
  | 0 => [⟨25,61,.constant 0⟩]
  | 9 => [⟨18,19,.constant 0⟩,
          ⟨19,20,.binary .lt (.reg 19) (.literal 4)⟩]
  | 13 => [⟨4,22,.constant 1⟩,
          ⟨5,23,.binary .lt (.reg 22) (.literal 4)⟩]
  | 16 => [⟨4,25,.constant 2⟩,
          ⟨5,26,.binary .lt (.reg 25) (.literal 4)⟩]
  | 19 => [⟨4,28,.constant 3⟩,
          ⟨5,29,.binary .lt (.reg 28) (.literal 4)⟩]
  | 33 => [⟨0,61,.constant 1⟩]
  | 41 => [⟨0,61,.constant 0⟩]
  | 42 => [⟨0,61,.constant 0⟩]
  | 43 => [⟨0,61,.constant 0⟩]
  | _ => []

def parentContexts : Nat → List Write
  | 0 => [⟨47,14,.constant 0⟩,
          ⟨48,15,.binary .lt (.reg 14) (.literal 4)⟩]
  | 2 => [⟨4,17,.constant 1⟩,
          ⟨5,18,.binary .lt (.reg 17) (.literal 4)⟩]
  | 4 => [⟨4,20,.constant 2⟩,
          ⟨5,21,.binary .lt (.reg 20) (.literal 4)⟩]
  | 6 => [⟨4,23,.constant 3⟩,
          ⟨5,24,.binary .lt (.reg 23) (.literal 4)⟩]
  | _ => []

def mainOracles : Nat → List Write
  | 0 => [⟨7,25,.constant 0⟩]
  | 5 => [⟨0,25,.constant 1⟩]
  | 14 => [⟨0,25,.constant 0⟩]
  | 15 => [⟨0,25,.constant 0⟩]
  | 16 => [⟨0,25,.constant 0⟩]
  | _ => []

def taus : Nat → List Write
  | 0 => [⟨2,40,.constant 0⟩,
          ⟨4,40,.constant 1⟩]
  | 2 => [⟨3,6,.binary .le (.reg 7) (.literal 1)⟩]
  | 4 => [⟨4,14,.binary .ge (.reg 15) (.literal 6)⟩]
  | 7 => [⟨0,13,.constant 6⟩]
  | 8 => [⟨0,13,.constant 3⟩]
  | 14 => [⟨0,40,.constant 0⟩,
          ⟨2,40,.constant 0⟩]
  | 19 => [⟨1,28,.constant 0⟩]
  | 20 => [⟨5,29,.binary .lt (.reg 30) (.reg 31)⟩]
  | 22 => [⟨0,40,.constant 0⟩]
  | 25 => [⟨0,40,.constant 0⟩]
  | 28 => [⟨0,28,.binary .add (.reg 28) (.literal 1)⟩]
  | _ => []

def rotationLoop : Nat → List Write
  | 0 => [⟨7,27,.constant 0⟩,
          ⟨8,26,.constant 0⟩]
  | 2 => [⟨1,7,.constant 0⟩]
  | 10 => [⟨0,26,.constant 1⟩,
          ⟨1,27,.constant 1⟩]
  | 17 => [⟨0,26,.constant 0⟩,
          ⟨1,27,.constant 0⟩,
          ⟨2,7,.binary .add (.reg 7) (.literal 1)⟩]
  | 18 => [⟨0,26,.constant 0⟩,
          ⟨1,27,.constant 0⟩]
  | _ => []

def helper9 : Nat → List Write
  | 0 => [⟨19,36,.constant 0⟩,
          ⟨20,35,.constant 0⟩,
          ⟨21,34,.constant 0⟩,
          ⟨22,33,.constant 0⟩]
  | 14 => [⟨0,35,.constant 1⟩,
          ⟨1,36,.constant 1⟩]
  | 20 => [⟨0,35,.constant 0⟩,
          ⟨1,36,.constant 0⟩]
  | 21 => [⟨0,35,.constant 0⟩,
          ⟨1,36,.constant 0⟩]
  | 24 => [⟨0,33,.constant 1⟩,
          ⟨1,34,.constant 1⟩]
  | 30 => [⟨0,33,.constant 0⟩,
          ⟨1,34,.constant 0⟩]
  | 31 => [⟨0,33,.constant 0⟩,
          ⟨1,34,.constant 0⟩]
  | _ => []

def paramContexts : Nat → List Write
  | 0 => [⟨8,25,.constant 0⟩]
  | 15 => [⟨0,25,.constant 1⟩]
  | 21 => [⟨0,25,.constant 0⟩]
  | 22 => [⟨0,25,.constant 0⟩]
  | _ => []

def virtualBind : Nat → List Write
  | 0 => [⟨45,162,.constant 0⟩,
          ⟨46,160,.constant 0⟩,
          ⟨47,159,.constant 0⟩,
          ⟨48,158,.constant 0⟩,
          ⟨49,161,.constant 0⟩]
  | 25 => [⟨3,15,.binary .ne (.reg 16) (.reg 18)⟩]
  | 32 => [⟨2,30,.constant 0⟩,
          ⟨4,32,.binary .lt (.reg 30) (.reg 31)⟩]
  | 44 => [⟨0,160,.constant 1⟩]
  | 53 => [⟨0,160,.constant 0⟩]
  | 60 => [⟨0,160,.constant 0⟩]
  | 65 => [⟨0,159,.constant 1⟩]
  | 74 => [⟨0,159,.constant 0⟩]
  | 81 => [⟨0,159,.constant 0⟩]
  | 83 => [⟨0,75,.binary .eq (.reg 76) (.literal 0)⟩]
  | 97 => [⟨2,83,.binary .gt (.reg 84) (.reg 86)⟩]
  | 101 => [⟨2,87,.binary .ne (.reg 88) (.reg 90)⟩]
  | 110 => [⟨2,94,.binary .ne (.reg 95) (.reg 97)⟩]
  | 114 => [⟨2,98,.binary .ne (.reg 99) (.reg 101)⟩]
  | 120 => [⟨0,102,.binary .ne (.reg 103) (.reg 105)⟩]
  | 133 => [⟨2,162,.constant 1⟩]
  | 144 => [⟨0,162,.constant 0⟩]
  | 148 => [⟨0,158,.constant 1⟩]
  | 158 => [⟨0,161,.constant 1⟩]
  | 160 => [⟨4,162,.constant 0⟩]
  | 162 => [⟨0,158,.constant 0⟩]
  | 172 => [⟨0,161,.constant 0⟩]
  | 173 => [⟨0,161,.constant 0⟩]
  | 174 => [⟨0,158,.constant 0⟩,
          ⟨4,162,.constant 0⟩]
  | _ => []

def accBind : Nat → List Write
  | 0 => [⟨31,130,.constant 0⟩,
          ⟨32,131,.constant 0⟩]
  | 2 => [⟨3,9,.binary .mul (.literal 2) (.reg 10)⟩,
          ⟨4,6,.binary .ne (.reg 7) (.reg 9)⟩]
  | 11 => [⟨0,11,.binary .ne (.reg 12) (.reg 14)⟩]
  | 13 => [⟨2,20,.constant 0⟩,
          ⟨3,21,.binary .lt (.reg 20) (.literal 2)⟩]
  | 27 => [⟨4,36,.constant 1⟩,
          ⟨5,37,.binary .lt (.reg 36) (.literal 2)⟩]
  | 37 => [⟨0,33,.binary .ne (.reg 34) (.reg 38)⟩]
  | 39 => [⟨4,43,.constant 1⟩,
          ⟨5,44,.binary .lt (.reg 43) (.literal 2)⟩]
  | 48 => [⟨0,40,.binary .ne (.reg 41) (.reg 45)⟩]
  | 70 => [⟨8,80,.constant 0⟩,
          ⟨9,81,.binary .lt (.reg 80) (.literal 2)⟩]
  | 79 => [⟨0,130,.constant 1⟩]
  | 80 => [⟨5,87,.constant 0⟩,
          ⟨6,88,.binary .lt (.reg 87) (.literal 2)⟩]
  | 83 => [⟨9,95,.constant 1⟩,
          ⟨10,96,.binary .lt (.reg 95) (.literal 2)⟩]
  | 88 => [⟨0,130,.constant 0⟩]
  | 90 => [⟨0,131,.constant 1⟩]
  | 91 => [⟨5,102,.constant 1⟩,
          ⟨6,103,.binary .lt (.reg 102) (.literal 2)⟩]
  | 96 => [⟨0,131,.constant 0⟩]
  | 97 => [⟨0,131,.constant 0⟩]
  | 98 => [⟨0,130,.constant 0⟩]
  | _ => []

def helper13 : Nat → List Write
  | 0 => [⟨33,124,.constant 0⟩,
          ⟨34,123,.constant 0⟩,
          ⟨35,126,.constant 0⟩,
          ⟨36,125,.constant 0⟩,
          ⟨37,122,.constant 0⟩]
  | 11 => [⟨0,10,.binary .ne (.reg 11) (.reg 13)⟩]
  | 27 => [⟨2,29,.binary .ne (.reg 30) (.reg 32)⟩]
  | 34 => [⟨2,33,.binary .ne (.reg 34) (.reg 36)⟩]
  | 40 => [⟨2,37,.binary .ne (.reg 38) (.reg 40)⟩]
  | 55 => [⟨0,125,.constant 1⟩,
          ⟨1,126,.constant 1⟩]
  | 64 => [⟨0,125,.constant 0⟩,
          ⟨1,126,.constant 0⟩]
  | 67 => [⟨0,125,.constant 0⟩,
          ⟨1,126,.constant 0⟩]
  | 83 => [⟨2,124,.constant 1⟩]
  | 93 => [⟨0,124,.constant 0⟩]
  | 96 => [⟨2,123,.constant 1⟩]
  | 106 => [⟨0,123,.constant 0⟩]
  | 108 => [⟨0,122,.constant 1⟩]
  | 109 => [⟨6,124,.constant 0⟩,
          ⟨9,123,.constant 0⟩]
  | 117 => [⟨0,122,.constant 0⟩]
  | 118 => [⟨0,122,.constant 0⟩,
          ⟨4,123,.constant 0⟩,
          ⟨5,124,.constant 0⟩]
  | _ => []

def rotationStep : Nat → List Write
  | 0 => [⟨35,154,.constant 0⟩]
  | 23 => [⟨3,39,.constant 0⟩,
          ⟨4,40,.binary .lt (.reg 39) (.literal 4)⟩]
  | 30 => [⟨19,72,.binary .mul (.literal 2) (.reg 73)⟩]
  | 31 => [⟨10,77,.binary .mul (.literal 2) (.reg 78)⟩]
  | 37 => [⟨2,154,.constant 1⟩]
  | 47 => [⟨0,154,.constant 0⟩]
  | 51 => [⟨15,105,.binary .mul (.literal 2) (.reg 106)⟩]
  | 70 => [⟨2,154,.constant 0⟩]
  | 75 => [⟨0,154,.constant 0⟩]
  | _ => []

def matrixPoint : Nat → List Write
  | 0 => [⟨7,30,.constant 0⟩,
          ⟨8,29,.constant 0⟩]
  | 2 => [⟨1,7,.constant 0⟩]
  | 3 => [⟨5,8,.binary .lt (.reg 9) (.reg 10)⟩]
  | 14 => [⟨0,29,.constant 1⟩,
          ⟨1,30,.constant 1⟩]
  | 21 => [⟨0,29,.constant 0⟩,
          ⟨1,30,.constant 0⟩,
          ⟨2,7,.binary .add (.reg 7) (.literal 1)⟩]
  | 22 => [⟨0,29,.constant 0⟩,
          ⟨1,30,.constant 0⟩]
  | _ => []

def helper17 : Nat → List Write
  | 25 => [⟨11,36,.binary .eq (.literal 2) (.literal 0)⟩]
  | 27 => [⟨0,34,.binary .rem (.reg 35) (.literal 2)⟩,
          ⟨1,33,.binary .eq (.reg 34) (.literal 0)⟩]
  | 30 => [⟨2,32,.binary .eq (.reg 37) (.reg 39)⟩]
  | 31 => [⟨0,40,.binary .gt (.reg 41) (.literal 0)⟩]
  | 34 => [⟨0,32,.constant 0⟩]
  | 37 => [⟨2,32,.binary .le (.reg 43) (.reg 45)⟩]
  | 39 => [⟨2,47,.binary .ne (.reg 48) (.reg 50)⟩]
  | _ => []

def helper20 : Nat → List Write
  | 0 => [⟨14,80,.constant 0⟩,
          ⟨15,79,.constant 0⟩,
          ⟨16,78,.constant 0⟩]
  | 13 => [⟨2,14,.binary .ne (.reg 15) (.reg 17)⟩]
  | 33 => [⟨0,80,.constant 1⟩]
  | 36 => [⟨19,80,.constant 0⟩]
  | 45 => [⟨0,79,.constant 1⟩]
  | 46 => [⟨3,80,.constant 0⟩]
  | 54 => [⟨9,79,.constant 0⟩,
          ⟨12,80,.constant 0⟩]
  | 60 => [⟨0,79,.constant 0⟩]
  | 62 => [⟨0,78,.constant 1⟩]
  | 68 => [⟨0,78,.constant 0⟩]
  | 69 => [⟨0,78,.constant 0⟩]
  | 70 => [⟨0,79,.constant 0⟩]
  | 71 => [⟨0,80,.constant 0⟩]
  | _ => []

def helper21 : Nat → List Write
  | 0 => [⟨8,27,.constant 0⟩]
  | 15 => [⟨0,27,.constant 1⟩]
  | 21 => [⟨0,27,.constant 0⟩]
  | 22 => [⟨0,27,.constant 0⟩]
  | _ => []

def helper22 : Nat → List Write
  | 0 => [⟨16,43,.constant 0⟩]
  | 25 => [⟨0,43,.constant 1⟩]
  | 33 => [⟨0,43,.constant 0⟩]
  | 34 => [⟨0,43,.constant 0⟩]
  | 35 => [⟨0,43,.constant 0⟩]
  | _ => []

def inputBind : Nat → List Write
  | 0 => [⟨20,73,.constant 0⟩]
  | 21 => [⟨3,29,.binary .add (.reg 30) (.literal 1)⟩,
          ⟨4,26,.binary .ne (.reg 27) (.reg 29)⟩]
  | 32 => [⟨2,73,.constant 1⟩]
  | 34 => [⟨19,73,.constant 0⟩]
  | 39 => [⟨0,73,.constant 0⟩]
  | 42 => [⟨3,73,.constant 0⟩]
  | _ => []

def knownPoint : Nat → List Write
  | 0 => [⟨6,36,.constant 0⟩]
  | 5 => [⟨0,36,.constant 1⟩]
  | 13 => [⟨0,36,.constant 0⟩]
  | 19 => [⟨0,36,.constant 0⟩]
  | _ => []

def switchOracles : Nat → List Write
  | 0 => [⟨7,24,.constant 0⟩]
  | 5 => [⟨0,24,.constant 1⟩]
  | 14 => [⟨0,24,.constant 0⟩]
  | 15 => [⟨0,24,.constant 0⟩]
  | 16 => [⟨0,24,.constant 0⟩]
  | _ => []

def helper28 : Nat → List Write
  | 0 => [⟨36,121,.constant 0⟩,
          ⟨37,120,.constant 0⟩]
  | 24 => [⟨2,51,.binary .ne (.reg 52) (.reg 54)⟩]
  | 42 => [⟨2,32,.binary .ne (.reg 33) (.reg 35)⟩]
  | 50 => [⟨1,61,.binary .add (.reg 62) (.reg 64)⟩,
          ⟨2,58,.binary .ne (.reg 59) (.reg 61)⟩]
  | 68 => [⟨3,67,.binary .ne (.reg 68) (.reg 70)⟩]
  | 79 => [⟨3,81,.binary .mul (.literal 2) (.reg 82)⟩,
          ⟨4,78,.binary .ne (.reg 79) (.reg 81)⟩]
  | 83 => [⟨2,83,.binary .ne (.reg 84) (.reg 86)⟩]
  | 88 => [⟨0,120,.constant 1⟩,
          ⟨1,121,.constant 1⟩]
  | 94 => [⟨0,120,.constant 0⟩,
          ⟨1,121,.constant 0⟩]
  | 95 => [⟨0,120,.constant 0⟩,
          ⟨1,121,.constant 0⟩]
  | _ => []

def knownLoop : Nat → List Write
  | 0 => [⟨7,27,.constant 0⟩,
          ⟨8,26,.constant 0⟩]
  | 2 => [⟨1,7,.constant 0⟩]
  | 10 => [⟨0,26,.constant 1⟩,
          ⟨1,27,.constant 1⟩]
  | 17 => [⟨0,26,.constant 0⟩,
          ⟨1,27,.constant 0⟩,
          ⟨2,7,.binary .add (.reg 7) (.literal 1)⟩]
  | 18 => [⟨0,26,.constant 0⟩,
          ⟨1,27,.constant 0⟩]
  | _ => []

def extractLoop : Nat → List Write
  | 0 => [⟨7,27,.constant 0⟩,
          ⟨8,26,.constant 0⟩]
  | 2 => [⟨1,7,.constant 0⟩]
  | 10 => [⟨0,26,.constant 1⟩,
          ⟨1,27,.constant 1⟩]
  | 17 => [⟨0,26,.constant 0⟩,
          ⟨1,27,.constant 0⟩,
          ⟨2,7,.binary .add (.reg 7) (.literal 1)⟩]
  | 18 => [⟨0,26,.constant 0⟩,
          ⟨1,27,.constant 0⟩]
  | _ => []

def topProducts : Nat → List Write
  | 0 => [⟨10,44,.constant 0⟩]
  | 2 => [⟨0,44,.constant 1⟩]
  | 4 => [⟨1,8,.constant 0⟩]
  | 7 => [⟨0,9,.binary .lt (.reg 10) (.reg 11)⟩]
  | 11 => [⟨1,44,.constant 0⟩,
          ⟨4,44,.constant 0⟩]
  | 13 => [⟨12,29,.binary .lt (.reg 27) (.reg 28)⟩]
  | 14 => [⟨9,36,.binary .lt (.reg 34) (.reg 35)⟩]
  | 16 => [⟨4,44,.constant 0⟩]
  | 19 => [⟨3,44,.constant 1⟩]
  | 22 => [⟨0,8,.binary .add (.reg 8) (.literal 1)⟩]
  | 25 => [⟨0,44,.constant 0⟩]
  | _ => []

def productLayers : Nat → List Write
  | 0 => [⟨10,52,.constant 0⟩,
          ⟨11,51,.constant 0⟩,
          ⟨12,50,.constant 0⟩]
  | 5 => [⟨1,10,.constant 0⟩]
  | 10 => [⟨0,11,.binary .lt (.reg 12) (.reg 13)⟩]
  | 12 => [⟨12,27,.binary .lt (.reg 25) (.reg 26)⟩]
  | 19 => [⟨4,52,.constant 1⟩,
          ⟨7,51,.constant 1⟩,
          ⟨10,50,.constant 1⟩]
  | 22 => [⟨1,52,.constant 0⟩]
  | 25 => [⟨2,51,.constant 0⟩]
  | 28 => [⟨5,50,.constant 0⟩]
  | 32 => [⟨0,10,.binary .add (.reg 10) (.literal 1)⟩,
          ⟨1,50,.constant 0⟩,
          ⟨2,51,.constant 0⟩,
          ⟨3,52,.constant 0⟩]
  | _ => []

def directUsed : Nat → List Write
  | 12 => [⟨8,20,.binary .lt (.reg 18) (.reg 19)⟩]
  | 14 => [⟨0,70,.binary .eq (.reg 71) (.literal 0)⟩]
  | 42 => [⟨10,56,.binary .lt (.reg 54) (.reg 55)⟩]
  | 46 => [⟨8,63,.binary .lt (.reg 61) (.reg 62)⟩]
  | _ => []

def helper39 : Nat → List Write
  | 3 => [⟨3,5,.binary .sub (.reg 6) (.literal 1)⟩]
  | 24 => [⟨19,42,.binary .sub (.reg 43) (.literal 1)⟩]
  | _ => []

def helper40 : Nat → List Write
  | 0 => [⟨6,44,.constant 0⟩]
  | 4 => [⟨1,44,.constant 1⟩]
  | 27 => [⟨4,44,.constant 0⟩]
  | 28 => [⟨0,44,.constant 0⟩]
  | 29 => [⟨0,44,.constant 0⟩]
  | _ => []

def helper44 : Nat → List Write
  | 0 => [⟨23,233,.constant 0⟩,
          ⟨24,232,.constant 0⟩,
          ⟨25,231,.constant 0⟩,
          ⟨26,230,.constant 0⟩]
  | 2 => [⟨2,12,.binary .ne (.reg 13) (.reg 15)⟩]
  | 10 => [⟨0,16,.binary .ne (.reg 17) (.reg 19)⟩]
  | 36 => [⟨9,78,.binary .sub (.reg 79) (.reg 80)⟩]
  | 47 => [⟨13,103,.binary .lt (.reg 101) (.reg 102)⟩]
  | 68 => [⟨5,127,.binary .lt (.reg 125) (.reg 126)⟩]
  | 76 => [⟨0,232,.constant 1⟩,
          ⟨1,233,.constant 1⟩]
  | 85 => [⟨0,230,.constant 1⟩,
          ⟨1,231,.constant 1⟩]
  | 88 => [⟨0,232,.constant 0⟩,
          ⟨1,233,.constant 0⟩]
  | 91 => [⟨0,232,.constant 0⟩,
          ⟨1,233,.constant 0⟩]
  | 102 => [⟨0,230,.constant 0⟩,
          ⟨1,231,.constant 0⟩]
  | 109 => [⟨0,230,.constant 0⟩,
          ⟨1,231,.constant 0⟩]
  | _ => []

def stackedUsed : Nat → List Write
  | 12 => [⟨8,20,.binary .lt (.reg 18) (.reg 19)⟩]
  | 14 => [⟨0,70,.binary .eq (.reg 71) (.literal 0)⟩]
  | 42 => [⟨10,56,.binary .lt (.reg 54) (.reg 55)⟩]
  | 46 => [⟨8,63,.binary .lt (.reg 61) (.reg 62)⟩]
  | _ => []

def extractStep : Nat → List Write
  | 0 => [⟨25,82,.constant 0⟩]
  | 8 => [⟨2,82,.constant 1⟩]
  | 20 => [⟨0,82,.constant 0⟩]
  | 48 => [⟨1,82,.constant 0⟩]
  | 55 => [⟨0,82,.constant 0⟩]
  | _ => []

def directIssue : Nat → List Write
  | 0 => [⟨11,6,.constant 0⟩,
          ⟨13,7,.constant 0⟩]
  | 3 => [⟨0,8,.binary .lt (.reg 9) (.reg 10)⟩]
  | 4 => [⟨4,15,.binary .lt (.reg 13) (.reg 14)⟩]
  | 26 => [⟨9,42,.binary .ne (.reg 43) (.reg 44)⟩]
  | 29 => [⟨5,45,.binary .ne (.reg 46) (.reg 47)⟩]
  | 35 => [⟨7,57,.binary .gt (.reg 58) (.reg 59)⟩]
  | 39 => [⟨2,6,.binary .add (.reg 6) (.reg 64)⟩,
          ⟨3,7,.binary .add (.reg 7) (.literal 1)⟩]
  | _ => []

def repeatProducts : Nat → List Write
  | 0 => [⟨4,50,.constant 0⟩,
          ⟨6,7,.constant 0⟩]
  | 3 => [⟨0,8,.binary .lt (.reg 9) (.reg 10)⟩]
  | 10 => [⟨1,50,.constant 1⟩]
  | 12 => [⟨1,27,.binary .lt (.reg 24) (.reg 26)⟩]
  | 23 => [⟨8,50,.constant 0⟩]
  | 25 => [⟨0,7,.binary .add (.reg 7) (.literal 1)⟩]
  | 26 => [⟨0,50,.constant 0⟩]
  | 27 => [⟨0,50,.constant 0⟩]
  | _ => []

def productLayer : Nat → List Write
  | 0 => [⟨14,7,.binary .add (.reg 8) (.literal 1)⟩]
  | 2 => [⟨2,9,.binary .ne (.reg 10) (.reg 12)⟩]
  | 7 => [⟨2,13,.binary .ne (.reg 14) (.reg 16)⟩]
  | 14 => [⟨0,17,.binary .ne (.reg 18) (.reg 20)⟩]
  | 21 => [⟨14,43,.binary .lt (.reg 41) (.reg 42)⟩]
  | 49 => [⟨14,86,.binary .lt (.reg 84) (.reg 85)⟩]
  | _ => []

def helper54 : Nat → List Write
  | 7 => [⟨18,49,.binary .mul (.reg 50) (.reg 51)⟩]
  | 8 => [⟨18,63,.binary .mul (.reg 64) (.reg 65)⟩]
  | _ => []

def helper55 : Nat → List Write
  | 2 => [⟨2,4,.binary .ne (.reg 5) (.reg 7)⟩]
  | _ => []

def stageWeights : Nat → List Write
  | 0 => [⟨25,134,.constant 0⟩,
          ⟨26,133,.constant 0⟩,
          ⟨27,132,.constant 0⟩,
          ⟨28,131,.constant 0⟩]
  | 8 => [⟨2,13,.binary .eq (.reg 14) (.reg 16)⟩]
  | 11 => [⟨6,19,.binary .add (.reg 20) (.literal 3)⟩,
          ⟨7,17,.binary .eq (.reg 18) (.reg 19)⟩]
  | 14 => [⟨1,86,.constant 0⟩]
  | 15 => [⟨3,21,.binary .ge (.reg 22) (.literal 10)⟩]
  | 21 => [⟨0,87,.binary .lt (.reg 88) (.reg 89)⟩]
  | 26 => [⟨9,99,.binary .lt (.reg 97) (.reg 98)⟩]
  | 47 => [⟨9,120,.binary .lt (.reg 118) (.reg 119)⟩]
  | 60 => [⟨0,131,.constant 1⟩,
          ⟨1,132,.constant 1⟩]
  | 66 => [⟨0,133,.constant 1⟩,
          ⟨1,134,.constant 1⟩]
  | 77 => [⟨0,131,.constant 0⟩,
          ⟨1,132,.constant 0⟩]
  | 83 => [⟨0,131,.constant 0⟩,
          ⟨1,132,.constant 0⟩]
  | 85 => [⟨0,133,.constant 0⟩,
          ⟨1,134,.constant 0⟩]
  | 86 => [⟨0,133,.constant 0⟩,
          ⟨1,134,.constant 0⟩]
  | 88 => [⟨0,86,.binary .add (.reg 86) (.literal 1)⟩]
  | _ => []

def helper58 : Nat → List Write
  | 0 => [⟨10,10,.binary .ne (.reg 11) (.reg 12)⟩]
  | 2 => [⟨5,13,.binary .ge (.reg 14) (.reg 15)⟩]
  | 5 => [⟨3,17,.binary .shl (.literal 1) (.reg 18)⟩,
          ⟨7,19,.binary .shl (.literal 1) (.reg 20)⟩]
  | 11 => [⟨1,25,.binary .shl (.literal 1) (.reg 26)⟩,
          ⟨2,21,.binary .mul (.reg 22) (.reg 25)⟩,
          ⟨9,30,.binary .sub (.reg 31) (.reg 32)⟩,
          ⟨13,33,.binary .add (.reg 34) (.literal 32)⟩,
          ⟨14,29,.binary .lt (.reg 30) (.reg 33)⟩]
  | _ => []

def stackedIssue : Nat → List Write
  | 0 => [⟨11,6,.constant 0⟩,
          ⟨13,7,.constant 0⟩]
  | 3 => [⟨0,8,.binary .lt (.reg 9) (.reg 10)⟩]
  | 4 => [⟨4,15,.binary .lt (.reg 13) (.reg 14)⟩]
  | 26 => [⟨9,42,.binary .ne (.reg 43) (.reg 44)⟩]
  | 29 => [⟨5,45,.binary .ne (.reg 46) (.reg 47)⟩]
  | 35 => [⟨7,57,.binary .gt (.reg 58) (.reg 59)⟩]
  | 39 => [⟨2,6,.binary .add (.reg 6) (.reg 64)⟩,
          ⟨3,7,.binary .add (.reg 7) (.literal 1)⟩]
  | _ => []

def directBind : Nat → List Write
  | 0 => [⟨26,119,.constant 0⟩,
          ⟨27,117,.constant 0⟩,
          ⟨28,118,.constant 0⟩]
  | 4 => [⟨0,5,.binary .ne (.reg 6) (.reg 8)⟩]
  | 6 => [⟨2,14,.constant 0⟩,
          ⟨4,16,.binary .lt (.reg 14) (.reg 15)⟩]
  | 46 => [⟨0,117,.constant 1⟩]
  | 55 => [⟨0,117,.constant 0⟩]
  | 62 => [⟨0,117,.constant 0⟩]
  | 67 => [⟨2,61,.binary .ne (.reg 62) (.reg 64)⟩]
  | 73 => [⟨2,65,.binary .ne (.reg 66) (.reg 68)⟩]
  | 82 => [⟨2,72,.binary .gt (.reg 73) (.reg 75)⟩]
  | 95 => [⟨2,119,.constant 1⟩]
  | 105 => [⟨0,119,.constant 0⟩]
  | 107 => [⟨0,118,.constant 1⟩]
  | 108 => [⟨4,119,.constant 0⟩]
  | 116 => [⟨0,118,.constant 0⟩]
  | 117 => [⟨0,118,.constant 0⟩,
          ⟨8,119,.constant 0⟩]
  | _ => []

def productCubics : Nat → List Write
  | 2 => [⟨1,7,.constant 0⟩]
  | 5 => [⟨0,8,.binary .lt (.reg 9) (.reg 10)⟩]
  | 8 => [⟨4,15,.binary .lt (.reg 13) (.reg 14)⟩]
  | 19 => [⟨0,7,.binary .add (.reg 7) (.literal 1)⟩]
  | _ => []

def variableStep : Nat → List Write
  | 4 => [⟨7,26,.constant 0⟩,
          ⟨8,27,.binary .lt (.reg 26) (.literal 2)⟩]
  | 6 => [⟨3,29,.constant 1⟩,
          ⟨4,30,.binary .lt (.reg 29) (.literal 2)⟩]
  | _ => []

def helper70 : Nat → List Write
  | 0 => [⟨59,972,.constant 0⟩,
          ⟨60,976,.constant 0⟩,
          ⟨61,975,.constant 0⟩,
          ⟨62,974,.constant 0⟩,
          ⟨63,973,.constant 0⟩,
          ⟨64,972,.constant 1⟩]
  | 10 => [⟨2,15,.binary .ne (.reg 16) (.reg 18)⟩]
  | 15 => [⟨2,19,.binary .ne (.reg 20) (.reg 22)⟩]
  | 18 => [⟨2,23,.binary .ne (.reg 24) (.reg 26)⟩]
  | 21 => [⟨2,27,.binary .ne (.reg 28) (.reg 30)⟩]
  | 24 => [⟨2,31,.binary .ne (.reg 32) (.reg 34)⟩]
  | 27 => [⟨2,35,.binary .ne (.reg 36) (.reg 38)⟩]
  | 30 => [⟨2,39,.binary .ne (.reg 40) (.reg 42)⟩]
  | 33 => [⟨0,44,.binary .add (.reg 45) (.literal 1)⟩,
          ⟨3,43,.binary .ne (.reg 44) (.reg 47)⟩]
  | 36 => [⟨3,51,.binary .shl (.literal 1) (.reg 52)⟩,
          ⟨4,48,.binary .ne (.reg 49) (.reg 51)⟩]
  | 40 => [⟨2,56,.binary .ne (.reg 57) (.reg 59)⟩]
  | 65 => [⟨2,89,.binary .ne (.reg 90) (.reg 92)⟩]
  | 92 => [⟨0,133,.binary .ne (.reg 134) (.reg 136)⟩]
  | 94 => [⟨1,103,.binary .ne (.reg 104) (.reg 109)⟩]
  | 115 => [⟨3,184,.binary .lt (.reg 185) (.literal 2)⟩]
  | 122 => [⟨3,200,.binary .ge (.reg 201) (.literal 2)⟩]
  | 130 => [⟨3,235,.binary .shl (.literal 1) (.reg 236)⟩,
          ⟨8,238,.binary .gt (.reg 239) (.literal 0)⟩]
  | 150 => [⟨0,976,.constant 1⟩]
  | 151 => [⟨2,250,.binary .ne (.reg 251) (.reg 253)⟩]
  | 161 => [⟨2,255,.binary .ne (.reg 256) (.reg 258)⟩]
  | 176 => [⟨3,319,.binary .gt (.reg 320) (.literal 0)⟩]
  | 201 => [⟨2,975,.constant 1⟩]
  | 203 => [⟨2,975,.constant 0⟩]
  | 207 => [⟨0,974,.constant 1⟩]
  | 212 => [⟨0,975,.constant 0⟩]
  | 219 => [⟨0,976,.constant 0⟩]
  | 223 => [⟨8,974,.constant 0⟩]
  | 236 => [⟨0,974,.constant 0⟩]
  | 238 => [⟨5,471,.binary .sub (.reg 472) (.literal 1)⟩]
  | 242 => [⟨5,480,.binary .sub (.reg 481) (.reg 482)⟩,
          ⟨9,483,.binary .shl (.literal 1) (.reg 484)⟩,
          ⟨13,485,.binary .shl (.literal 1) (.reg 486)⟩]
  | 255 => [⟨17,880,.binary .sub (.reg 881) (.literal 1)⟩]
  | 289 => [⟨4,663,.binary .shl (.literal 1) (.reg 664)⟩,
          ⟨5,662,.binary .sub (.reg 663) (.literal 1)⟩]
  | 293 => [⟨0,534,.binary .ne (.reg 535) (.reg 537)⟩]
  | 295 => [⟨4,972,.constant 0⟩,
          ⟨5,973,.constant 1⟩]
  | 300 => [⟨2,973,.constant 0⟩]
  | 305 => [⟨0,973,.constant 0⟩]
  | 333 => [⟨0,934,.binary .ne (.reg 935) (.reg 937)⟩]
  | 350 => [⟨2,559,.binary .ne (.reg 560) (.reg 562)⟩]
  | 375 => [⟨1,976,.constant 0⟩]
  | 377 => [⟨2,589,.binary .mul (.reg 590) (.reg 592)⟩]
  | 379 => [⟨11,703,.binary .mul (.reg 704) (.reg 705)⟩,
          ⟨16,707,.binary .add (.reg 708) (.literal 1)⟩,
          ⟨19,706,.binary .mul (.reg 707) (.reg 709)⟩]
  | 380 => [⟨7,799,.binary .mul (.reg 800) (.reg 801)⟩]
  | 402 => [⟨0,974,.constant 0⟩,
          ⟨1,975,.constant 0⟩]
  | 406 => [⟨8,812,.binary .shl (.reg 813) (.reg 814)⟩,
          ⟨11,811,.binary .bor (.reg 812) (.reg 815)⟩]
  | 409 => [⟨0,976,.constant 0⟩]
  | 413 => [⟨10,823,.binary .mul (.reg 824) (.reg 825)⟩,
          ⟨13,822,.binary .band (.reg 823) (.reg 826)⟩]
  | 427 => [⟨11,836,.binary .add (.reg 837) (.reg 838)⟩]
  | 430 => [⟨11,764,.binary .add (.reg 765) (.reg 766)⟩]
  | 438 => [⟨11,771,.binary .mul (.reg 772) (.reg 773)⟩,
          ⟨16,775,.binary .add (.reg 776) (.literal 1)⟩,
          ⟨19,774,.binary .mul (.reg 775) (.reg 777)⟩]
  | 442 => [⟨8,611,.binary .shl (.reg 612) (.reg 613)⟩,
          ⟨11,610,.binary .bor (.reg 611) (.reg 614)⟩]
  | _ => []

def commitRoots : Nat → List Write
  | 4 => [⟨1,11,.constant 0⟩]
  | 7 => [⟨0,12,.binary .lt (.reg 13) (.reg 14)⟩]
  | 10 => [⟨4,19,.binary .lt (.reg 17) (.reg 18)⟩]
  | 13 => [⟨8,27,.binary .lt (.reg 25) (.reg 26)⟩]
  | 14 => [⟨8,37,.binary .lt (.reg 35) (.reg 36)⟩]
  | 15 => [⟨5,31,.binary .lt (.reg 29) (.reg 30)⟩]
  | 16 => [⟨5,41,.binary .lt (.reg 39) (.reg 40)⟩]
  | 21 => [⟨4,45,.binary .lt (.reg 43) (.reg 44)⟩]
  | 27 => [⟨0,11,.binary .add (.reg 11) (.literal 1)⟩]
  | _ => []

def quadraticSteps : Nat → List Write
  | 2 => [⟨2,6,.binary .ne (.reg 7) (.reg 9)⟩]
  | _ => []

def helper73 : Nat → List Write
  | 0 => [⟨10,53,.constant 0⟩,
          ⟨11,52,.constant 0⟩,
          ⟨12,53,.constant 1⟩,
          ⟨13,52,.constant 1⟩]
  | 9 => [⟨1,52,.constant 0⟩]
  | 13 => [⟨0,14,.binary .sub (.reg 15) (.literal 1)⟩,
          ⟨1,11,.binary .ne (.reg 12) (.reg 14)⟩]
  | 24 => [⟨1,53,.constant 0⟩]
  | 25 => [⟨7,29,.binary .add (.reg 30) (.literal 1)⟩,
          ⟨22,41,.binary .lt (.reg 39) (.reg 40)⟩]
  | 27 => [⟨10,53,.constant 0⟩]
  | 30 => [⟨3,53,.constant 1⟩]
  | _ => []

def indices : Nat → List Write
  | 4 => [⟨3,7,.binary .sub (.reg 8) (.literal 1)⟩,
          ⟨8,10,.binary .mul (.reg 11) (.literal 8)⟩]
  | 14 => [⟨0,25,.binary .eq (.literal 8) (.literal 0)⟩]
  | 15 => [⟨0,22,.binary .div (.reg 23) (.literal 8)⟩]
  | 16 => [⟨1,26,.constant 0⟩]
  | 19 => [⟨0,32,.binary .eq (.literal 8) (.literal 0)⟩]
  | 21 => [⟨0,29,.binary .div (.reg 30) (.literal 8)⟩,
          ⟨1,27,.binary .lt (.reg 28) (.reg 29)⟩]
  | 22 => [⟨3,33,.binary .mul (.literal 8) (.reg 34)⟩]
  | 24 => [⟨8,43,.binary .add (.reg 44) (.literal 1)⟩]
  | 25 => [⟨8,48,.binary .add (.reg 49) (.literal 2)⟩]
  | 26 => [⟨8,53,.binary .add (.reg 54) (.literal 3)⟩]
  | 27 => [⟨8,58,.binary .add (.reg 59) (.literal 4)⟩]
  | 28 => [⟨8,63,.binary .add (.reg 64) (.literal 5)⟩]
  | 29 => [⟨8,68,.binary .add (.reg 69) (.literal 6)⟩]
  | 30 => [⟨8,73,.binary .add (.reg 74) (.literal 7)⟩]
  | 32 => [⟨3,77,.binary .band (.reg 78) (.reg 81)⟩]
  | 33 => [⟨0,26,.binary .add (.reg 26) (.literal 1)⟩]
  | _ => []

def extensionPath : Nat → List Write
  | 6 => [⟨0,12,.binary .ne (.reg 13) (.reg 15)⟩]
  | 13 => [⟨1,21,.constant 0⟩]
  | 16 => [⟨0,22,.binary .lt (.reg 23) (.reg 24)⟩]
  | 23 => [⟨2,30,.binary .ne (.reg 31) (.reg 33)⟩]
  | 24 => [⟨0,46,.binary .ne (.reg 47) (.reg 48)⟩]
  | 26 => [⟨12,42,.binary .lt (.reg 40) (.reg 41)⟩]
  | 38 => [⟨0,21,.binary .add (.reg 21) (.literal 1)⟩]
  | _ => []

def drawRows : Nat → List Write
  | 2 => [⟨1,5,.constant 0⟩]
  | 10 => [⟨0,5,.binary .add (.reg 5) (.literal 1)⟩]
  | _ => []

def helper81 : Nat → List Write
  | 0 => [⟨10,53,.constant 0⟩,
          ⟨11,52,.constant 0⟩,
          ⟨12,53,.constant 1⟩,
          ⟨13,52,.constant 1⟩]
  | 9 => [⟨1,52,.constant 0⟩]
  | 13 => [⟨0,14,.binary .sub (.reg 15) (.literal 1)⟩,
          ⟨1,11,.binary .ne (.reg 12) (.reg 14)⟩]
  | 24 => [⟨1,53,.constant 0⟩]
  | 25 => [⟨7,29,.binary .add (.reg 30) (.literal 1)⟩,
          ⟨22,41,.binary .lt (.reg 39) (.reg 40)⟩]
  | 27 => [⟨10,53,.constant 0⟩]
  | 30 => [⟨3,53,.constant 1⟩]
  | _ => []

def multiPath : Nat → List Write
  | 0 => [⟨13,162,.constant 0⟩,
          ⟨17,6,.binary .gt (.reg 7) (.literal 32)⟩]
  | 3 => [⟨0,0,.constant 0⟩]
  | 11 => [⟨0,10,.binary .ne (.reg 11) (.reg 13)⟩]
  | 13 => [⟨3,15,.binary .shl (.literal 1) (.reg 16)⟩,
          ⟨5,17,.constant 0⟩]
  | 16 => [⟨0,18,.binary .lt (.reg 19) (.reg 20)⟩]
  | 17 => [⟨4,25,.binary .lt (.reg 23) (.reg 24)⟩]
  | 20 => [⟨6,26,.binary .ge (.reg 27) (.reg 28)⟩]
  | 23 => [⟨3,29,.binary .gt (.reg 30) (.literal 0)⟩]
  | 25 => [⟨0,38,.binary .ne (.reg 39) (.reg 40)⟩]
  | 27 => [⟨5,33,.binary .sub (.reg 34) (.literal 1)⟩,
          ⟨7,36,.binary .lt (.reg 33) (.reg 35)⟩]
  | 29 => [⟨0,0,.constant 0⟩]
  | 32 => [⟨3,31,.binary .ge (.reg 32) (.reg 37)⟩]
  | 33 => [⟨0,17,.binary .add (.reg 17) (.literal 1)⟩]
  | 35 => [⟨1,44,.constant 0⟩]
  | 38 => [⟨5,45,.binary .lt (.reg 46) (.reg 47)⟩]
  | 39 => [⟨8,54,.binary .lt (.reg 52) (.reg 53)⟩]
  | 40 => [⟨1,59,.constant 0⟩,
          ⟨3,60,.constant 0⟩]
  | 42 => [⟨5,58,.binary .lt (.reg 56) (.reg 57)⟩]
  | 43 => [⟨5,61,.binary .lt (.reg 62) (.reg 63)⟩]
  | 47 => [⟨4,65,.binary .add (.reg 66) (.literal 1)⟩]
  | 49 => [⟨0,44,.binary .add (.reg 44) (.literal 1)⟩]
  | 51 => [⟨5,144,.binary .eq (.reg 145) (.reg 146)⟩]
  | 52 => [⟨0,162,.constant 1⟩,
          ⟨2,70,.constant 0⟩]
  | 56 => [⟨0,147,.binary .eq (.reg 148) (.reg 149)⟩]
  | 57 => [⟨0,0,.constant 0⟩]
  | 59 => [⟨0,71,.binary .lt (.reg 72) (.reg 73)⟩]
  | 66 => [⟨0,151,.binary .eq (.reg 152) (.literal 1)⟩]
  | 69 => [⟨9,86,.binary .eq (.literal 2) (.literal 0)⟩]
  | 73 => [⟨0,84,.binary .rem (.reg 85) (.literal 2)⟩,
          ⟨1,83,.binary .eq (.reg 84) (.literal 0)⟩]
  | 74 => [⟨0,139,.binary .ne (.reg 140) (.reg 141)⟩]
  | 75 => [⟨1,154,.binary .eq (.reg 155) (.literal 0)⟩]
  | 76 => [⟨4,88,.binary .add (.reg 89) (.literal 1)⟩]
  | 79 => [⟨1,162,.constant 0⟩]
  | 82 => [⟨0,87,.binary .lt (.reg 88) (.reg 90)⟩]
  | 84 => [⟨0,162,.constant 0⟩]
  | 85 => [⟨1,60,.binary .add (.reg 60) (.literal 1)⟩,
          ⟨2,162,.constant 0⟩]
  | 88 => [⟨8,96,.binary .add (.reg 97) (.literal 1)⟩]
  | 90 => [⟨0,107,.binary .ge (.reg 108) (.reg 109)⟩]
  | 92 => [⟨4,98,.binary .add (.reg 99) (.literal 1)⟩,
          ⟨5,92,.binary .eq (.reg 93) (.reg 98)⟩]
  | 95 => [⟨7,103,.binary .add (.reg 104) (.literal 1)⟩]
  | 97 => [⟨1,59,.binary .add (.reg 59) (.literal 1)⟩,
          ⟨2,70,.binary .add (.reg 70) (.literal 1)⟩,
          ⟨7,118,.binary .eq (.literal 2) (.literal 0)⟩]
  | 98 => [⟨1,70,.binary .add (.reg 70) (.literal 2)⟩]
  | 99 => [⟨0,116,.binary .rem (.reg 117) (.literal 2)⟩,
          ⟨1,115,.binary .eq (.reg 116) (.literal 0)⟩]
  | 100 => [⟨7,125,.binary .eq (.literal 2) (.literal 0)⟩]
  | 103 => [⟨0,123,.binary .div (.reg 124) (.literal 2)⟩]
  | _ => []

def stackedBind : Nat → List Write
  | 0 => [⟨26,119,.constant 0⟩,
          ⟨27,117,.constant 0⟩,
          ⟨28,118,.constant 0⟩]
  | 4 => [⟨0,5,.binary .ne (.reg 6) (.reg 8)⟩]
  | 6 => [⟨2,14,.constant 0⟩,
          ⟨4,16,.binary .lt (.reg 14) (.reg 15)⟩]
  | 46 => [⟨0,117,.constant 1⟩]
  | 55 => [⟨0,117,.constant 0⟩]
  | 62 => [⟨0,117,.constant 0⟩]
  | 67 => [⟨2,61,.binary .ne (.reg 62) (.reg 64)⟩]
  | 73 => [⟨2,65,.binary .ne (.reg 66) (.reg 68)⟩]
  | 82 => [⟨2,72,.binary .gt (.reg 73) (.reg 75)⟩]
  | 95 => [⟨2,119,.constant 1⟩]
  | 105 => [⟨0,119,.constant 0⟩]
  | 107 => [⟨0,118,.constant 1⟩]
  | 108 => [⟨4,119,.constant 0⟩]
  | 116 => [⟨0,118,.constant 0⟩]
  | 117 => [⟨0,118,.constant 0⟩,
          ⟨8,119,.constant 0⟩]
  | _ => []

def helper85 : Nat → List Write
  | 0 => [⟨10,53,.constant 0⟩,
          ⟨11,52,.constant 0⟩,
          ⟨12,53,.constant 1⟩,
          ⟨13,52,.constant 1⟩]
  | 9 => [⟨1,52,.constant 0⟩]
  | 13 => [⟨0,14,.binary .sub (.reg 15) (.literal 1)⟩,
          ⟨1,11,.binary .ne (.reg 12) (.reg 14)⟩]
  | 24 => [⟨1,53,.constant 0⟩]
  | 25 => [⟨7,29,.binary .add (.reg 30) (.literal 1)⟩,
          ⟨22,41,.binary .lt (.reg 39) (.reg 40)⟩]
  | 27 => [⟨10,53,.constant 0⟩]
  | 30 => [⟨3,53,.constant 1⟩]
  | _ => []

def helper86 : Nat → List Write
  | 0 => [⟨10,53,.constant 0⟩,
          ⟨11,52,.constant 0⟩,
          ⟨12,53,.constant 1⟩,
          ⟨13,52,.constant 1⟩]
  | 9 => [⟨1,52,.constant 0⟩]
  | 13 => [⟨0,14,.binary .sub (.reg 15) (.literal 1)⟩,
          ⟨1,11,.binary .ne (.reg 12) (.reg 14)⟩]
  | 24 => [⟨1,53,.constant 0⟩]
  | 25 => [⟨7,29,.binary .add (.reg 30) (.literal 1)⟩,
          ⟨22,41,.binary .lt (.reg 39) (.reg 40)⟩]
  | 27 => [⟨10,53,.constant 0⟩]
  | 30 => [⟨3,53,.constant 1⟩]
  | _ => []

def helper88 : Nat → List Write
  | 0 => [⟨37,529,.constant 0⟩,
          ⟨38,532,.constant 0⟩,
          ⟨39,531,.constant 0⟩,
          ⟨40,530,.constant 0⟩,
          ⟨41,529,.constant 1⟩]
  | 9 => [⟨2,13,.binary .ne (.reg 14) (.reg 16)⟩]
  | 16 => [⟨0,23,.binary .add (.reg 24) (.literal 1)⟩,
          ⟨3,22,.binary .ne (.reg 23) (.reg 26)⟩]
  | 18 => [⟨3,28,.binary .shl (.literal 1) (.reg 29)⟩]
  | 20 => [⟨2,30,.binary .ne (.reg 31) (.reg 33)⟩]
  | 24 => [⟨2,35,.binary .ne (.reg 36) (.reg 38)⟩]
  | 28 => [⟨2,39,.binary .ne (.reg 40) (.reg 42)⟩]
  | 31 => [⟨2,43,.binary .ne (.reg 44) (.reg 46)⟩]
  | 34 => [⟨2,47,.binary .ne (.reg 48) (.reg 50)⟩]
  | 52 => [⟨0,71,.binary .ne (.reg 72) (.reg 74)⟩]
  | 98 => [⟨2,532,.constant 1⟩]
  | 100 => [⟨2,532,.constant 0⟩]
  | 104 => [⟨0,531,.constant 1⟩]
  | 109 => [⟨0,532,.constant 0⟩]
  | 118 => [⟨8,531,.constant 0⟩]
  | 131 => [⟨0,531,.constant 0⟩]
  | 133 => [⟨5,260,.binary .sub (.reg 261) (.literal 1)⟩]
  | 137 => [⟨5,269,.binary .sub (.reg 270) (.reg 271)⟩,
          ⟨9,272,.binary .shl (.literal 1) (.reg 273)⟩,
          ⟨13,274,.binary .shl (.literal 1) (.reg 275)⟩]
  | 150 => [⟨17,453,.binary .sub (.reg 454) (.literal 1)⟩]
  | 188 => [⟨4,529,.constant 0⟩,
          ⟨5,530,.constant 1⟩]
  | 191 => [⟨2,530,.constant 0⟩]
  | 194 => [⟨0,530,.constant 0⟩]
  | 212 => [⟨0,507,.binary .ne (.reg 508) (.reg 510)⟩]
  | 246 => [⟨0,531,.constant 0⟩,
          ⟨1,532,.constant 0⟩]
  | 248 => [⟨12,398,.binary .mul (.reg 399) (.reg 400)⟩,
          ⟨17,402,.binary .add (.reg 403) (.literal 1)⟩,
          ⟨20,401,.binary .mul (.reg 402) (.reg 404)⟩]
  | _ => []

def helper89 : Nat → List Write
  | 0 => [⟨10,53,.constant 0⟩,
          ⟨11,52,.constant 0⟩,
          ⟨12,53,.constant 1⟩,
          ⟨13,52,.constant 1⟩]
  | 9 => [⟨1,52,.constant 0⟩]
  | 13 => [⟨0,14,.binary .sub (.reg 15) (.literal 1)⟩,
          ⟨1,11,.binary .ne (.reg 12) (.reg 14)⟩]
  | 24 => [⟨1,53,.constant 0⟩]
  | 25 => [⟨7,29,.binary .add (.reg 30) (.literal 1)⟩,
          ⟨22,41,.binary .lt (.reg 39) (.reg 40)⟩]
  | 27 => [⟨10,53,.constant 0⟩]
  | 30 => [⟨3,53,.constant 1⟩]
  | _ => []

def helper90 : Nat → List Write
  | 1 => [⟨10,9,.binary .mul (.reg 10) (.reg 11)⟩]
  | 6 => [⟨0,12,.binary .ne (.reg 13) (.reg 15)⟩]
  | 28 => [⟨2,36,.binary .ne (.reg 37) (.reg 39)⟩]
  | _ => []

def helper94 : Nat → List Write
  | 20 => [⟨0,15,.binary .ne (.reg 16) (.reg 21)⟩]
  | 30 => [⟨4,33,.binary .mul (.reg 34) (.reg 38)⟩]
  | 52 => [⟨2,56,.binary .ne (.reg 57) (.reg 59)⟩]
  | 84 => [⟨4,114,.binary .mul (.reg 115) (.reg 119)⟩,
          ⟨5,111,.binary .ne (.reg 112) (.reg 114)⟩]
  | _ => []

def internalNode : Nat → List Write
  | 4 => [⟨11,16,.constant 0⟩,
          ⟨12,17,.binary .lt (.reg 16) (.literal 4)⟩]
  | 7 => [⟨3,19,.constant 1⟩,
          ⟨4,20,.binary .lt (.reg 19) (.literal 4)⟩]
  | 8 => [⟨3,22,.constant 2⟩,
          ⟨4,23,.binary .lt (.reg 22) (.literal 4)⟩]
  | 9 => [⟨3,25,.constant 3⟩,
          ⟨4,26,.binary .lt (.reg 25) (.literal 4)⟩]
  | _ => []

def helper98 : Nat → List Write
  | 0 => [⟨8,27,.constant 0⟩]
  | 15 => [⟨0,27,.constant 1⟩]
  | 21 => [⟨0,27,.constant 0⟩]
  | 22 => [⟨0,27,.constant 0⟩]
  | _ => []

def helper99 : Nat → List Write
  | 1 => [⟨10,9,.binary .mul (.reg 10) (.reg 11)⟩]
  | 6 => [⟨0,12,.binary .ne (.reg 13) (.reg 15)⟩]
  | 28 => [⟨2,36,.binary .ne (.reg 37) (.reg 39)⟩]
  | _ => []

def helper100 : Nat → List Write
  | 20 => [⟨0,15,.binary .ne (.reg 16) (.reg 21)⟩]
  | 30 => [⟨4,33,.binary .mul (.reg 34) (.reg 38)⟩]
  | 52 => [⟨2,56,.binary .ne (.reg 57) (.reg 59)⟩]
  | 84 => [⟨4,114,.binary .mul (.reg 115) (.reg 119)⟩,
          ⟨5,111,.binary .ne (.reg 112) (.reg 114)⟩]
  | _ => []

def helper101 : Nat → List Write
  | 0 => [⟨10,53,.constant 0⟩,
          ⟨11,52,.constant 0⟩,
          ⟨12,53,.constant 1⟩,
          ⟨13,52,.constant 1⟩]
  | 9 => [⟨1,52,.constant 0⟩]
  | 13 => [⟨0,14,.binary .sub (.reg 15) (.literal 1)⟩,
          ⟨1,11,.binary .ne (.reg 12) (.reg 14)⟩]
  | 24 => [⟨1,53,.constant 0⟩]
  | 25 => [⟨7,29,.binary .add (.reg 30) (.literal 1)⟩,
          ⟨22,41,.binary .lt (.reg 39) (.reg 40)⟩]
  | 27 => [⟨10,53,.constant 0⟩]
  | 30 => [⟨3,53,.constant 1⟩]
  | _ => []

def helper102 : Nat → List Write
  | 0 => [⟨65,479,.constant 0⟩,
          ⟨66,478,.constant 0⟩,
          ⟨67,480,.constant 0⟩,
          ⟨68,479,.constant 1⟩]
  | 9 => [⟨2,33,.binary .ne (.reg 34) (.reg 36)⟩]
  | 16 => [⟨3,40,.binary .ge (.reg 41) (.literal 2)⟩]
  | 31 => [⟨9,110,.binary .sub (.reg 111) (.literal 1)⟩]
  | 35 => [⟨7,114,.binary .sub (.reg 115) (.literal 1)⟩]
  | 39 => [⟨5,116,.binary .sub (.reg 117) (.reg 118)⟩,
          ⟨9,119,.binary .shl (.literal 1) (.reg 120)⟩,
          ⟨13,121,.binary .shl (.literal 1) (.reg 122)⟩,
          ⟨20,125,.binary .sub (.reg 126) (.literal 1)⟩]
  | 43 => [⟨7,130,.binary .sub (.reg 131) (.literal 1)⟩]
  | 58 => [⟨9,300,.binary .sub (.reg 301) (.literal 1)⟩,
          ⟨15,304,.binary .sub (.reg 305) (.literal 2)⟩,
          ⟨17,307,.binary .lt (.reg 304) (.reg 306)⟩]
  | 89 => [⟨0,168,.binary .ne (.reg 169) (.reg 171)⟩]
  | 108 => [⟨3,478,.constant 1⟩]
  | 122 => [⟨2,193,.binary .ne (.reg 194) (.reg 196)⟩]
  | 131 => [⟨2,480,.constant 1⟩]
  | 137 => [⟨2,479,.constant 0⟩,
          ⟨5,478,.constant 0⟩,
          ⟨8,480,.constant 0⟩]
  | 140 => [⟨2,223,.binary .mul (.reg 224) (.reg 226)⟩]
  | 143 => [⟨4,423,.binary .add (.reg 424) (.literal 1)⟩,
          ⟨8,422,.binary .eq (.reg 423) (.reg 425)⟩]
  | 149 => [⟨0,480,.constant 0⟩]
  | 156 => [⟨0,478,.constant 0⟩]
  | 162 => [⟨3,480,.constant 0⟩,
          ⟨4,478,.constant 0⟩]
  | 186 => [⟨8,245,.binary .shl (.reg 246) (.reg 247)⟩,
          ⟨11,244,.binary .bor (.reg 245) (.reg 248)⟩]
  | _ => []

def helper103 : Nat → List Write
  | 20 => [⟨0,15,.binary .ne (.reg 16) (.reg 21)⟩]
  | 30 => [⟨4,33,.binary .mul (.reg 34) (.reg 38)⟩]
  | 52 => [⟨2,56,.binary .ne (.reg 57) (.reg 59)⟩]
  | 84 => [⟨4,114,.binary .mul (.reg 115) (.reg 119)⟩,
          ⟨5,111,.binary .ne (.reg 112) (.reg 114)⟩]
  | _ => []

def helper104 : Nat → List Write
  | 0 => [⟨10,86,.constant 0⟩]
  | 3 => [⟨6,10,.constant 0⟩,
          ⟨8,12,.binary .lt (.reg 10) (.reg 11)⟩]
  | 20 => [⟨3,86,.constant 1⟩]
  | 30 => [⟨8,38,.binary .mul (.reg 39) (.reg 40)⟩]
  | 39 => [⟨10,86,.constant 0⟩]
  | 48 => [⟨0,86,.constant 0⟩]
  | _ => []

def helper109 : Nat → List Write
  | 1 => [⟨10,9,.binary .mul (.reg 10) (.reg 11)⟩]
  | 6 => [⟨0,12,.binary .ne (.reg 13) (.reg 15)⟩]
  | 28 => [⟨2,36,.binary .ne (.reg 37) (.reg 39)⟩]
  | _ => []

def helper110 : Nat → List Write
  | 0 => [⟨55,356,.constant 0⟩,
          ⟨56,355,.constant 0⟩,
          ⟨57,357,.constant 0⟩,
          ⟨58,356,.constant 1⟩]
  | 9 => [⟨2,33,.binary .ne (.reg 34) (.reg 36)⟩]
  | 16 => [⟨3,40,.binary .ge (.reg 41) (.literal 2)⟩]
  | 31 => [⟨9,110,.binary .sub (.reg 111) (.literal 1)⟩]
  | 35 => [⟨7,114,.binary .sub (.reg 115) (.literal 1)⟩]
  | 39 => [⟨5,116,.binary .sub (.reg 117) (.reg 118)⟩,
          ⟨9,119,.binary .shl (.literal 1) (.reg 120)⟩,
          ⟨13,121,.binary .shl (.literal 1) (.reg 122)⟩,
          ⟨20,125,.binary .sub (.reg 126) (.literal 1)⟩]
  | 43 => [⟨7,130,.binary .sub (.reg 131) (.literal 1)⟩]
  | 58 => [⟨9,186,.binary .sub (.reg 187) (.literal 1)⟩,
          ⟨15,190,.binary .sub (.reg 191) (.literal 2)⟩,
          ⟨17,193,.binary .lt (.reg 190) (.reg 192)⟩]
  | 105 => [⟨3,355,.constant 1⟩]
  | 115 => [⟨2,357,.constant 1⟩]
  | 117 => [⟨2,356,.constant 0⟩,
          ⟨5,355,.constant 0⟩,
          ⟨8,357,.constant 0⟩]
  | 121 => [⟨4,306,.binary .add (.reg 307) (.literal 1)⟩,
          ⟨8,305,.binary .eq (.reg 306) (.reg 308)⟩]
  | 126 => [⟨0,357,.constant 0⟩]
  | 131 => [⟨0,355,.constant 0⟩]
  | 135 => [⟨3,357,.constant 0⟩,
          ⟨4,355,.constant 0⟩]
  | _ => []

def tableWorker : Nat → List Write
  | 0 => [⟨24,12,.binary .lt (.reg 9) (.reg 11)⟩]
  | 16 => [⟨8,42,.binary .lt (.reg 39) (.reg 41)⟩]
  | _ => []

def tableLeaves : Nat → List Write
  | 0 => [⟨10,59,.constant 0⟩,
          ⟨11,58,.constant 0⟩]
  | 11 => [⟨0,59,.constant 1⟩]
  | 17 => [⟨0,58,.constant 1⟩,
          ⟨2,23,.constant 0⟩]
  | 23 => [⟨0,24,.binary .lt (.reg 25) (.reg 26)⟩]
  | 25 => [⟨16,58,.constant 0⟩]
  | 26 => [⟨1,59,.constant 0⟩]
  | 29 => [⟨0,58,.constant 0⟩,
          ⟨1,59,.constant 0⟩]
  | 31 => [⟨3,58,.constant 1⟩]
  | 33 => [⟨12,50,.binary .lt (.reg 48) (.reg 49)⟩]
  | 37 => [⟨0,58,.constant 0⟩]
  | 39 => [⟨0,59,.constant 0⟩]
  | 42 => [⟨0,23,.binary .add (.reg 23) (.literal 1)⟩]
  | _ => []

def writes : Nat → Nat → List Write
  | 0 => v16
  | 1 => batch16
  | 4 => general
  | 5 => direct
  | 6 => fused
  | 7 => prefixed
  | 9 => relation
  | 10 => accumulator
  | 11 => monomial
  | 12 => prefixMono
  | 13 => pair
  | 14 => batchPair
  | 16 => batchSingle
  | 19 => key
  | 20 => keyBatch
  | 22 => stacked
  | 23 => algebra
  | 24 => stackedAlgebra
  | 26 => packedRounds
  | 27 => packedVisits
  | 28 => round
  | 29 => zeroRounds
  | 30 => checks
  | 31 => batchFold
  | 35 => liftChecks
  | 36 => plainChecks
  | 39 => liftChecksOutsideFold
  | 40 => plainChecksOutsideFold
  | 43 => dispatch
  | 50 => plainStep
  | 51 => liftStep
  | 52 => beep
  | 53 => liftStepOutsideFold
  | 54 => plainStepOutsideFold
  | 55 => profileHash
  | 57 => helper2
  | 58 => helper3
  | 59 => parentContexts
  | 60 => mainOracles
  | 61 => taus
  | 62 => rotationLoop
  | 64 => helper9
  | 65 => paramContexts
  | 66 => virtualBind
  | 67 => accBind
  | 68 => helper13
  | 69 => rotationStep
  | 70 => matrixPoint
  | 72 => helper17
  | 75 => helper20
  | 76 => helper21
  | 77 => helper22
  | 78 => inputBind
  | 79 => knownPoint
  | 80 => switchOracles
  | 83 => helper28
  | 84 => knownLoop
  | 85 => extractLoop
  | 88 => topProducts
  | 90 => productLayers
  | 92 => directUsed
  | 94 => helper39
  | 95 => helper40
  | 99 => helper44
  | 102 => stackedUsed
  | 104 => extractStep
  | 105 => directIssue
  | 107 => repeatProducts
  | 108 => productLayer
  | 109 => helper54
  | 110 => helper55
  | 112 => stageWeights
  | 113 => helper58
  | 115 => stackedIssue
  | 116 => directBind
  | 118 => productCubics
  | 120 => variableStep
  | 125 => helper70
  | 126 => commitRoots
  | 127 => quadraticSteps
  | 128 => helper73
  | 130 => indices
  | 131 => extensionPath
  | 135 => drawRows
  | 136 => helper81
  | 137 => multiPath
  | 139 => stackedBind
  | 140 => helper85
  | 141 => helper86
  | 143 => helper88
  | 144 => helper89
  | 145 => helper90
  | 149 => helper94
  | 151 => internalNode
  | 153 => helper98
  | 154 => helper99
  | 155 => helper100
  | 156 => helper101
  | 157 => helper102
  | 158 => helper103
  | 159 => helper104
  | 164 => helper109
  | 165 => helper110
  | 170 => tableWorker
  | 173 => tableLeaves
  | _ => fun _ => []

end FormalProof4FHE.HasteBoots.HayateRustSource.Words

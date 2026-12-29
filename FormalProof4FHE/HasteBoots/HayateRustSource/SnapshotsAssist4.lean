module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesAssist4
public import FormalProof4FHE.HasteBoots.HayateRustSnapshots

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace plainCube
def seen : Nat → Nat
  | 5 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end plainCube

namespace variableStep
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x6
  | 7 => 0x6
  | 9 => 0x6
  | 11 => 0x6
  | 13 => 0x6
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end variableStep

namespace liftCube
def seen : Nat → Nat
  | 5 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end liftCube

namespace hiddenCube
def seen : Nat → Nat
  | 5 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end hiddenCube

namespace plainContext
def seen : Nat → Nat
  | 7 => 0x2
  | 10 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end plainContext

namespace helper69
def seen : Nat → Nat
  | 3 => 0x2
  | 4 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper69

namespace helper70
def seen : Nat → Nat
  | 12 => 0xff7fdfdfe
  | 15 => 0xff7fdfdfe
  | 44 => 0xff7fdfdfe
  | 47 => 0x40000000
  | 48 => 0x40000000
  | 49 => 0x40000000
  | 50 => 0x40000000
  | 51 => 0x7f7fdfdfe
  | 52 => 0x40000000
  | 54 => 0x40000000
  | 56 => 0x40000000
  | 57 => 0x40000000
  | 60 => 0x40000000
  | 62 => 0x40000000
  | 63 => 0x40000000
  | 64 => 0x40000000
  | 65 => 0x40000000
  | 66 => 0x40000000
  | 67 => 0x40000000
  | 68 => 0x40000000
  | 69 => 0x40000000
  | 70 => 0x40000000
  | 71 => 0x40000000
  | 72 => 0x40000000
  | 73 => 0x40000000
  | 74 => 0xff7fdfdfe
  | 75 => 0x40000000
  | 76 => 0x40000000
  | 77 => 0xff7fdfdfe
  | 78 => 0x40000000
  | 79 => 0x40000000
  | 80 => 0x40000000
  | 81 => 0xff7fdfdfe
  | 82 => 0x40000000
  | 83 => 0x40000000
  | 84 => 0x40000000
  | 86 => 0x40000000
  | 87 => 0x40000000
  | 89 => 0x40000000
  | 90 => 0x40000000
  | 91 => 0x40000000
  | 93 => 0x40000000
  | 94 => 0xff7fdfdfe
  | 95 => 0x40000000
  | 96 => 0x40000000
  | 97 => 0x40000000
  | 98 => 0x40000000
  | 99 => 0x40000000
  | 100 => 0xff7fdfdfe
  | 101 => 0x40000002
  | 102 => 0x40000002
  | 103 => 0x40000002
  | 104 => 0x40000002
  | 105 => 0x40000006
  | 106 => 0x40000006
  | 107 => 0x40000006
  | 108 => 0x40000006
  | 109 => 0x40000006
  | 111 => 0x40000006
  | 113 => 0x4000000e
  | 114 => 0x40000006
  | 116 => 0x4000001e
  | 117 => 0xff7fdfdfe
  | 118 => 0x4000001e
  | 119 => 0x4000001e
  | 120 => 0x4000003e
  | 121 => 0x4000003e
  | 122 => 0x4000007e
  | 123 => 0x4000007e
  | 124 => 0x4000007e
  | 125 => 0x4000007e
  | 127 => 0x4000007e
  | 128 => 0x400000fe
  | 130 => 0x4000007e
  | 131 => 0x400001fe
  | 132 => 0x4000007e
  | 133 => 0x400001fe
  | 134 => 0x400001fe
  | 135 => 0x4000007e
  | 136 => 0x4000007e
  | 137 => 0x400001fe
  | 138 => 0x400001fe
  | 139 => 0x4000017e
  | 140 => 0x4000007e
  | 141 => 0x400001fe
  | 142 => 0x400001fe
  | 143 => 0x400001fe
  | 144 => 0x4000007e
  | 145 => 0x400001fe
  | 146 => 0x400001fe
  | 147 => 0x400121fe
  | 148 => 0x400001fe
  | 149 => 0x400001fe
  | 150 => 0xff7fdfdfe
  | 151 => 0x400125fe
  | 152 => 0x400001fe
  | 153 => 0x400001fe
  | 154 => 0xff7fdfdfe
  | 155 => 0x400125fe
  | 156 => 0x400001fe
  | 157 => 0x400001fe
  | 158 => 0x400001fe
  | 160 => 0x40012dfe
  | 161 => 0x40012dfe
  | 162 => 0x400001fe
  | 164 => 0x40012dfe
  | 165 => 0x40012dfe
  | 166 => 0x400001fe
  | 167 => 0x400001fe
  | 169 => 0x40013dfe
  | 170 => 0x40013dfe
  | 171 => 0x400021fe
  | 172 => 0x40017dfe
  | 173 => 0x400021fe
  | 174 => 0x4001fdfe
  | 175 => 0x400021fe
  | 176 => 0x400021fe
  | 177 => 0x4001fdfe
  | 178 => 0x400121fe
  | 179 => 0x400121fe
  | 180 => 0x4001fdfe
  | 181 => 0x4001fdfe
  | 183 => 0x4001fdfe
  | 184 => 0x4001fdfe
  | 186 => 0x4001fdfe
  | 187 => 0x4001fdfe
  | 188 => 0x4001fdfe
  | 189 => 0x4001fdfe
  | 190 => 0x4001fdfe
  | 191 => 0x4001fdfe
  | 192 => 0x4001fdfe
  | 193 => 0x4001fdfe
  | 194 => 0x4001fdfe
  | 195 => 0x4001fdfe
  | 196 => 0xc001fdfe
  | 197 => 0xc005fdfe
  | 198 => 0xc005fdfe
  | 199 => 0xc005fdfe
  | 200 => 0xc00dfdfe
  | 201 => 0xc00dfdfe
  | 202 => 0xc00dfdfe
  | 203 => 0xc00dfdfe
  | 204 => 0xc00dfdfe
  | 206 => 0xc00dfdfe
  | 208 => 0x1c00dfdfe
  | 209 => 0xc00dfdfe
  | 212 => 0x1c00dfdfe
  | 213 => 0xff7fdfdfe
  | 216 => 0x1c00dfdfe
  | 217 => 0xff7fdfdfe
  | 219 => 0x1c00dfdfe
  | 220 => 0xff7fdfdfe
  | 221 => 0x1c00dfdfe
  | 222 => 0x1c00dfdfe
  | 223 => 0x1c00dfdfe
  | 224 => 0x1c00dfdfe
  | 225 => 0x1c01dfdfe
  | 226 => 0x1c01dfdfe
  | 227 => 0x1c01dfdfe
  | 228 => 0x1c01dfdfe
  | 229 => 0x1c01dfdfe
  | 231 => 0x1c01dfdfe
  | 233 => 0x1c03dfdfe
  | 234 => 0x1c01dfdfe
  | 236 => 0x1c07dfdfe
  | 237 => 0xff7fdfdfe
  | 238 => 0x1c07dfdfe
  | 239 => 0x1c07dfdfe
  | 240 => 0x1c07dfdfe
  | 241 => 0x1c07dfdfe
  | 242 => 0x1c07dfdfe
  | 243 => 0x1c07dfdfe
  | 244 => 0xff7fdfdfe
  | 245 => 0x1c07dfdfe
  | 246 => 0x1c07dfdfe
  | 247 => 0x1c07dfdfe
  | 248 => 0x1c0fdfdfe
  | 250 => 0x1c0fdfdfe
  | 252 => 0x1c0fdfdfe
  | 253 => 0x1c0fdfdfe
  | 255 => 0x1c0fdfdfe
  | 256 => 0x1c0fdfdfe
  | 258 => 0x1c0fdfdfe
  | 259 => 0x1c0fdfdfe
  | 260 => 0x1c0fdfdfe
  | 261 => 0x1c0fdfdfe
  | 262 => 0x1c0fdfdfe
  | 263 => 0x3f7fdfdfe
  | 264 => 0x1c0fdfdfe
  | 265 => 0x1c1fdfdfe
  | 266 => 0xff7fdfdfe
  | 267 => 0x1c0fdfdfe
  | 268 => 0x1c1fdfdfe
  | 269 => 0xff7fdfdfe
  | 270 => 0x1c2fdfdfe
  | 271 => 0x1c1fdfdfe
  | 272 => 0x1c1fdfdfe
  | 273 => 0xff7fdfdfe
  | 274 => 0x1c2fdfdfe
  | 275 => 0x1c1fdfdfe
  | 276 => 0x1c1fdfdfe
  | 277 => 0x1c2fdfdfe
  | 278 => 0x1c2fdfdfe
  | 279 => 0x1c1fdfdfe
  | 280 => 0x3c1fdfdfe
  | 281 => 0x1c2fdfdfe
  | 282 => 0x1c2fdfdfe
  | 283 => 0x1c1fdfdfe
  | 284 => 0x1c2fdfdfe
  | 285 => 0x1c1fdfdfe
  | 286 => 0x1c2fdfdfe
  | 287 => 0x3c1fdfdfe
  | 289 => 0x1c2fdfdfe
  | 290 => 0x1f6fdfdfe
  | 291 => 0x3c1fdfdfe
  | 292 => 0x3c1fdfdfe
  | 294 => 0x1c2fdfdfe
  | 295 => 0x1f6fdfdfe
  | 296 => 0x3f7fdfdfe
  | 297 => 0x1c2fdfdfe
  | 298 => 0x1c2fdfdfe
  | 299 => 0x1f6fdfdfe
  | 301 => 0x3f7fdfdfe
  | 302 => 0x1f6fdfdfe
  | 303 => 0x1c2fdfdfe
  | 304 => 0x1f6fdfdfe
  | 306 => 0x7f7fdfdfe
  | 307 => 0x1f6fdfdfe
  | 308 => 0x1c2fdfdfe
  | 309 => 0x1f6fdfdfe
  | 311 => 0x7f7fdfdfe
  | 312 => 0x1f6fdfdfe
  | 314 => 0x1c2fdfdfe
  | 315 => 0x1f6fdfdfe
  | 316 => 0x7f7fdfdfe
  | 317 => 0x7f7fdfdfe
  | 319 => 0x1c2fdfdfe
  | 320 => 0x1f6fdfdfe
  | 321 => 0x7f7fdfdfe
  | 323 => 0x7f7fdfdfe
  | 324 => 0x1c2fdfdfe
  | 325 => 0x1f6fdfdfe
  | 326 => 0x1f6fdfdfe
  | 328 => 0x7f7fdfdfe
  | 329 => 0x7f7fdfdfe
  | 330 => 0x1c2fdfdfe
  | 331 => 0x1f6fdfdfe
  | 332 => 0x1f6fdfdfe
  | 334 => 0x7f7fdfdfe
  | 335 => 0xff7fdfdfe
  | 336 => 0x1c2fdfdfe
  | 337 => 0x1f6fdfdfe
  | 338 => 0x7f7fdfdfe
  | 339 => 0x7f7fdfdfe
  | 340 => 0x1c2fdfdfe
  | 341 => 0x1f6fdfdfe
  | 342 => 0xff7fdfdfe
  | 343 => 0x7f7fdfdfe
  | 344 => 0x1c2fdfdfe
  | 345 => 0x1c2fdfdfe
  | 347 => 0x1f6fdfdfe
  | 348 => 0x1f6fdfdfe
  | 349 => 0x7f7fdfdfe
  | 350 => 0x1c2fdfdfe
  | 351 => 0x1c2fdfdfe
  | 353 => 0x1f6fdfdfe
  | 354 => 0x1f6fdfdfe
  | 355 => 0x7f7fdfdfe
  | 356 => 0x1c2fdfdfe
  | 357 => 0x1c2fdfdfe
  | 358 => 0x1c2fdfdfe
  | 359 => 0x1f6fdfdfe
  | 360 => 0x1f6fdfdfe
  | 361 => 0x7f7fdfdfe
  | 362 => 0x1c6fdfdfe
  | 363 => 0x1f6fdfdfe
  | 364 => 0x1c2fdfdfe
  | 365 => 0x1f6fdfdfe
  | 366 => 0x1f6fdfdfe
  | 367 => 0xff7fdfdfe
  | 368 => 0x1c6fdfdfe
  | 369 => 0x1c6fdfdfe
  | 370 => 0x1f6fdfdfe
  | 371 => 0x1c2fdfdfe
  | 372 => 0x1f6fdfdfe
  | 373 => 0x1f6fdfdfe
  | 374 => 0x1f6fdfdfe
  | 375 => 0x1f6fdfdfe
  | 376 => 0xff7fdfdfe
  | 377 => 0xff7fdfdfe
  | 378 => 0x1c6fdfdfe
  | 379 => 0x1c2fdfdfe
  | 380 => 0x1f6fdfdfe
  | 381 => 0x1f6fdfdfe
  | 382 => 0x1f6fdfdfe
  | 383 => 0xff7fdfdfe
  | 384 => 0x1c6fdfdfe
  | 385 => 0x1f6fdfdfe
  | 386 => 0x1f6fdfdfe
  | 387 => 0x1f6fdfdfe
  | 388 => 0x1f6fdfdfe
  | 389 => 0xff7fdfdfe
  | 391 => 0x1c6fdfdfe
  | 392 => 0x1f6fdfdfe
  | 393 => 0x1f6fdfdfe
  | 394 => 0x1f6fdfdfe
  | 395 => 0x1f6fdfdfe
  | 396 => 0xff7fdfdfe
  | 398 => 0x1c6fdfdfe
  | 399 => 0x1f6fdfdfe
  | 400 => 0x1f6fdfdfe
  | 401 => 0x1f6fdfdfe
  | 402 => 0x1f6fdfdfe
  | 403 => 0xff7fdfdfe
  | 404 => 0x1c6fdfdfe
  | 405 => 0x1f6fdfdfe
  | 406 => 0x1f6fdfdfe
  | 407 => 0x1f6fdfdfe
  | 408 => 0x1f6fdfdfe
  | 409 => 0x1f6fdfdfe
  | 410 => 0xff7fdfdfe
  | 411 => 0x1c6fdfdfe
  | 412 => 0x1c6fdfdfe
  | 413 => 0x1f6fdfdfe
  | 414 => 0x1f6fdfdfe
  | 415 => 0x1f6fdfdfe
  | 416 => 0x1f6fdfdfe
  | 417 => 0xff7fdfdfe
  | 418 => 0x1d6fdfdfe
  | 419 => 0x1c6fdfdfe
  | 420 => 0x1f6fdfdfe
  | 421 => 0x1f6fdfdfe
  | 422 => 0x1f6fdfdfe
  | 423 => 0x1f6fdfdfe
  | 424 => 0xff7fdfdfe
  | 425 => 0x1f6fdfdfe
  | 426 => 0x1c6fdfdfe
  | 427 => 0x1f6fdfdfe
  | 428 => 0x1f6fdfdfe
  | 429 => 0x1f6fdfdfe
  | 430 => 0x1f6fdfdfe
  | 431 => 0x1f6fdfdfe
  | 432 => 0xff7fdfdfe
  | 433 => 0x1f6fdfdfe
  | 434 => 0x1c6fdfdfe
  | 435 => 0x1f6fdfdfe
  | 436 => 0x1f6fdfdfe
  | 437 => 0x1f6fdfdfe
  | 438 => 0x1f6fdfdfe
  | 439 => 0x1f6fdfdfe
  | 440 => 0xff7fdfdfe
  | 441 => 0x1f6fdfdfe
  | 442 => 0x1c6fdfdfe
  | 443 => 0x1c6fdfdfe
  | 444 => 0x1f6fdfdfe
  | 445 => 0x1f6fdfdfe
  | 446 => 0x1f6fdfdfe
  | 447 => 0x1f6fdfdfe
  | 448 => 0xff7fdfdfe
  | 449 => 0x1f6fdfdfe
  | 450 => 0x1c6fdfdfe
  | 451 => 0x1f6fdfdfe
  | 452 => 0x1f6fdfdfe
  | 453 => 0x1f6fdfdfe
  | 454 => 0x1f6fdfdfe
  | 455 => 0x1f6fdfdfe
  | 456 => 0x1c6fdfdfe
  | 457 => 0x1f6fdfdfe
  | 458 => 0x1f6fdfdfe
  | 459 => 0x1f6fdfdfe
  | 460 => 0x1f6fdfdfe
  | 461 => 0x1c6fdfdfe
  | 462 => 0x1f6fdfdfe
  | 463 => 0x1f6fdfdfe
  | 464 => 0x1f6fdfdfe
  | 465 => 0x1f6fdfdfe
  | 466 => 0x1f6fdfdfe
  | 467 => 0x1f6fdfdfe
  | 468 => 0x1f6fdfdfe
  | 469 => 0x1f6fdfdfe
  | 470 => 0x1f6fdfdfe
  | 471 => 0x1f6fdfdfe
  | 472 => 0x1f6fdfdfe
  | 473 => 0x1f6fdfdfe
  | 474 => 0x1f6fdfdfe
  | 475 => 0x1f6fdfdfe
  | 476 => 0x1f6fdfdfe
  | 477 => 0x1f6fdfdfe
  | 478 => 0x1f6fdfdfe
  | 479 => 0xff7fdfdfe
  | 480 => 0xff7fdfdfe
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper70

namespace commitRoots
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end commitRoots

namespace quadraticSteps
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end quadraticSteps

namespace helper73
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper73

namespace proofOfWork
def seen : Nat → Nat
  | 7 => 0x2
  | 10 => 0x6
  | 12 => 0xe
  | 15 => 0x1e
  | 16 => 0x1e
  | 17 => 0x3e
  | 18 => 0x7e
  | 19 => 0x7e
  | 20 => 0x7e
  | 21 => 0x7e
  | 22 => 0x7e
  | 23 => 0xfe
  | 24 => 0x7e
  | 25 => 0xfe
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end proofOfWork

namespace indices
def seen : Nat → Nat
  | 14 => 0x2
  | 15 => 0x2
  | 16 => 0x2
  | 17 => 0x2
  | 18 => 0x2
  | 20 => 0x2
  | 22 => 0x2
  | 23 => 0x2
  | 24 => 0x2
  | 25 => 0x2
  | 26 => 0x2
  | 27 => 0x2
  | 28 => 0x2
  | 29 => 0x2
  | 30 => 0x2
  | 31 => 0x2
  | 32 => 0x2
  | 33 => 0x2
  | 34 => 0x2
  | 35 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end indices

namespace extensionPath
def seen : Nat → Nat
  | 10 => 0x2
  | 31 => 0x2
  | 34 => 0x2
  | 35 => 0x2
  | 37 => 0x2
  | 38 => 0x2
  | 40 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end extensionPath

namespace tablePaths
def seen : Nat → Nat
  | 7 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end tablePaths

namespace liftContext
def seen : Nat → Nat
  | 5 => 0x2
  | 8 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end liftContext

namespace extensionCoin
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end extensionCoin


end FormalProof4FHE.HasteBoots.HayateRustSource

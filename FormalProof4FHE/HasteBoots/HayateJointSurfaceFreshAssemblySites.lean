module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedInstall

@[expose] public section
/-! Identify both continuations from returning shared products through registry assembly. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 62000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustTokens (Token)
open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
open Parents (Existing ambient localPointer)
open Loop.Wiring (front)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
    {ps : List (Passage S)} {p p' e : Passage S} {ev : Receipt}
    {a : Call α} {id tag : Nat} {fs : FoldSite}
    {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {pw : PowerMethods} {main : Bool} {gp : FoldParams}
open Loop (Incoming uniqueFrom)
open NativeRootMessage (Digest)
variable {ids : Fin 4 → Digest} {back : Incoming} {r : Passage S}
    {z : Datum} {result : List Datum} {t₁ t₂ : Heap} {P : Heap → Prop}
variable {ℓ : Nat} {proofs weights : List Datum} {keys gates : Datum}
    {shape : ShapeBuilder} {dims : Dimensions} {test₀ : DigitTest}
    {rs : List (List Datum)} {sh : Datum}
open HayateRustUllbcEffects (base)
variable {nf : Nat} {terms : List Datum} {q : Passage S} {ev₁ ev₂ : Receipt}
variable {build₀ : Nat → Nat → Nat → Option Datum}
open Loop.Wiring.Prelude (okValue)
variable {build : SwitchBuilders} {reg points : List Datum} {arg result₀ : Datum}
def FoldSite.mapProduct : FoldSite → Nat
  | .fused => 204 | .prefixed => 228 | .key => 255

def FoldSite.branchProduct : FoldSite → Nat
  | .fused => 208 | .prefixed => 232 | .key => 259

def FoldSite.tagProduct : FoldSite → Nat
  | .fused => 212 | .prefixed => 236 | .key => 263

def FoldSite.copyProduct : FoldSite → Nat
  | .fused => 217 | .prefixed => 241 | .key => 268

def FoldSite.replySlot : FoldSite → Nat
  | .fused => 295 | .prefixed => 315 | .key => 386

def FoldSite.pointsSlot : FoldSite → Nat
  | .fused => 292 | .prefixed => 312 | .key => 383

def FoldSite.flowProduct : FoldSite → Nat
  | .fused => 201 | .prefixed => 201 | .key => 645

def FoldSite.readCoeffs : FoldSite → Nat
  | .fused => 290 | .prefixed => 369 | .key => 335

def FoldSite.readKeys : FoldSite → Nat
  | .fused => 294 | .prefixed => 375 | .key => 339

def FoldSite.readValues : FoldSite → Nat
  | .fused => 299 | .prefixed => 382 | .key => 343

def FoldSite.extra : FoldSite → Nat
  | .fused => 304 | .prefixed => 390 | .key => 347

def FoldSite.assemble : FoldSite → Nat
  | .fused => 307 | .prefixed => 395 | .key => 347

def FoldSite.mapClaims : FoldSite → Nat
  | .fused => 309 | .prefixed => 398 | .key => 350

def FoldSite.branchClaims : FoldSite → Nat
  | .fused => 310 | .prefixed => 400 | .key => 352

def FoldSite.tagClaims : FoldSite → Nat
  | .fused => 311 | .prefixed => 402 | .key => 353

def FoldSite.copyClaims : FoldSite → Nat
  | .fused => 312 | .prefixed => 405 | .key => 354

def FoldSite.claimsSlot : FoldSite → Nat
  | .fused => 400 | .prefixed => 560 | .key => 469

def FoldSite.claimsFlow : FoldSite → Nat
  | .fused => 401 | .prefixed => 561 | .key => 470

def FoldSite.claimsReply : FoldSite → Nat
  | .fused => 403 | .prefixed => 563 | .key => 472

def FoldSite.flowClaims : FoldSite → Nat
  | .fused => 172 | .prefixed => 172 | .key => 608

def FoldSite.countSlot : FoldSite → Nat
  | .fused => 404 | .prefixed => 564 | .key => 473

def FoldSite.coeffView : FoldSite → Nat
  | .fused => 414 | .prefixed => 574 | .key => 481

def FoldSite.keysView : FoldSite → Nat
  | .fused => 418 | .prefixed => 578 | .key => 485

def FoldSite.evalView : FoldSite → Nat
  | .fused => 423 | .prefixed => 583 | .key => 490

def FoldSite.extrasSlot : FoldSite → Nat
  | .fused => 426 | .prefixed => 586 | .key => 493

def FoldSite.backwards : FoldSite → Incoming
  | .fused => fun
    | 204 => some 200
    | 208 => some 204
    | 212 => some 208
    | 217 => some 212
    | 294 => some 290
    | 299 => some 294
    | 304 => some 299
    | 307 => some 304
    | 309 => some 307
    | 310 => some 309
    | 311 => some 310
    | 312 => some 311
    | _ => none
  | .prefixed => fun
    | 228 => some 224
    | 232 => some 228
    | 236 => some 232
    | 241 => some 236
    | 375 => some 369
    | 382 => some 375
    | 390 => some 382
    | 395 => some 390
    | 398 => some 395
    | 400 => some 398
    | 402 => some 400
    | 405 => some 402
    | _ => none
  | .key => fun
    | 255 => some 251
    | 259 => some 255
    | 263 => some 259
    | 268 => some 263
    | 339 => some 335
    | 343 => some 339
    | 347 => some 343
    | 350 => some 347
    | 352 => some 350
    | 353 => some 352
    | 354 => some 353
    | _ => none

def FoldSite.beforeProduct : FoldSite → List Nat
  | .fused =>
    [0,2,5,10,14,17,19,21,22,24,25,27,28,30,31,33,34,35,36,39,
     42,44,45,47,50,52,53,54,56,59,61,63,64,66,69,71,73,74,77,79,
     81,83,84,85,86,87,88,89,90,92,93,96,98,101,103,104,107,109,114,116,
     119,120,122,123,126,127,130,131,132,133,135,136,139,141,143,146,148,151,152,156,
     159,162,164,166,167,169,170,172,173,174,175,177,178,179,180,181,182,183,184,185,
     186,187,188,189,190,191,192,193,194,195,196,197,198,201,202,205,206,207,209,210,
     213,214,219,224,225,229,233,237,239,242,247]
  | .prefixed =>
    [0,2,5,10,15,17,19,20,23,26,28,29,31,34,36,37,38,40,43,45,
     47,48,50,53,55,57,58,61,63,65,67,68,69,71,74,76,78,80,82,85,
     87,89,90,91,92,94,95,96,97,99,100,101,102,103,104,106,108,110,111,112,
     113,114,115,117,118,120,121,123,124,125,127,129,132,136,142,146,149,152,156,158,
     160,162,164,166,168,172,176,179,181,183,186,188,190,191,193,194,196,197,198,199,
     201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,
     221,222,225,226,229,230,231,233,234,237,238,243,248,249,253,257,261,263,266,271]
  | .key =>
    [0,2,4,7,11,14,16,18,20,22,24,26,28,30,32,34,36,37,40,44,
     46,47,49,53,55,57,59,63,66,69,70,71,73,77,80,82,84,88,91,93,
     94,95,96,97,98,99,100,101,102,103,104,106,107,110,112,114,117,119,122,124,
     128,129,131,133,135,139,141,144,146,149,151,153,154,155,156,157,158,160,161,163,
     164,167,168,170,172,174,176,179,181,182,184,185,188,189,191,192,194,195,196,197,
     198,199,201,202,203,204,205,206,208,209,210,211,212,213,215,216,218,221,222,227,
     229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,
     249,252,253,256,257,258,260,261,264,265,270,275,276,280,284,288,290,293,298]

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 160000 in
theorem FoldSite.assembly_paths (fs : FoldSite) :
    uniqueFrom fs.parent fs.backwards = true ∧
    onceAt fs.parent fs.product fs.beforeProduct = true := by
  cases fs <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

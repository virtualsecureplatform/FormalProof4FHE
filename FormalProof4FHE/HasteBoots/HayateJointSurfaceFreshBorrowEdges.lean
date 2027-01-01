module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBorrowView

@[expose] public section
/-! Certify unique Rust predecessors from each wrapper call back to the root borrow. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
def borrowPrior : Nat → Incoming
  | 5 => fun
    | 263 => some 261
    | 266 => some 263
    | 270 => some 265
    | 274 => some 270
    | 276 => some 274
    | 278 => some 276
    | 281 => some 278
    | 285 => some 281
    | 288 => some 285
    | 292 => some 288
    | 297 => some 292
    | _ => none
  | 6 => fun
    | 343 => some 340
    | 346 => some 343
    | 371 => some 367
    | 375 => some 371
    | 378 => some 375
    | 382 => some 378
    | 386 => some 382
    | 390 => some 386
    | 394 => some 390
    | 397 => some 394
    | _ => none
  | 7 => fun
    | 465 => some 459
    | 472 => some 465
    | 522 => some 517
    | 526 => some 522
    | 529 => some 526
    | 533 => some 529
    | 537 => some 533
    | 540 => some 537
    | 543 => some 540
    | 546 => some 543
    | _ => none
  | 19 => fun
    | 286 => some 284
    | 288 => some 286
    | 289 => some 288
    | 290 => some 289
    | 291 => some 290
    | 292 => some 291
    | 294 => some 292
    | 297 => some 294
    | _ => none
  | 20 => fun
    | 375 => some 371
    | 378 => some 375
    | 380 => some 378
    | 381 => some 380
    | 382 => some 381
    | 383 => some 382
    | 385 => some 383
    | _ => none
  | _ => fun _ => none

set_option maxHeartbeats 180000000 in
theorem schedule_previous (s : ScheduleSite) :
    uniqueFrom s.path.method (borrowPrior s.path.method) = true := by
  cases s <;> decide +kernel

theorem borrow_previous (bs : BorrowSite) :
    uniqueFrom bs.path.method (borrowPrior bs.path.method) = true := by
  cases bs
  · exact schedule_previous .direct
  · exact schedule_previous .fused
  · exact schedule_previous .prefixed
  · exact schedule_previous .direct
  · exact schedule_previous .fused
  · exact schedule_previous .prefixed
  · exact schedule_previous .singleKey
  · exact schedule_previous .batchKey

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

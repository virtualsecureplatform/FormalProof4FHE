module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPureTable

@[expose] public section
/-! Identify the root vector, both reborrows and the consuming call on every deferred path. -/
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
inductive BorrowSite where
  | plainDirect | plainFused | plainPrefixed
  | direct | fused | prefixed | singleKey | batchKey

structure BorrowPath where
  method : Nat
  vector : Nat
  borrow : Nat
  view : Nat
  init : Nat
  stages : Nat
  layouts : Option Nat
  consume : Nat
  sourceTy : Nat
  sliceTy : Nat
  targetTy : Nat

def BorrowSite.path : BorrowSite → BorrowPath
  | .plainDirect => ⟨5,330,261,414,15,263,none,266,8025,108692,8022⟩
  | .plainFused => ⟨6,433,340,565,15,343,none,346,11767,108749,11764⟩
  | .plainPrefixed => ⟨7,593,459,717,15,465,none,472,24392,108943,24389⟩
  | .direct => ⟨5,330,265,373,22,270,some 274,276,7962,108694,7959⟩
  | .fused => ⟨6,433,367,527,21,371,some 375,378,11719,108751,11716⟩
  | .prefixed => ⟨7,593,517,679,21,522,some 526,529,24345,108945,24342⟩
  | .singleKey => ⟨19,329,284,352,24,286,none,288,32454,109127,32451⟩
  | .batchKey => ⟨20,500,371,535,23,375,none,378,41952,109284,24369⟩

def ScheduleSite.borrow : ScheduleSite → BorrowSite
  | .direct => .direct
  | .fused => .fused
  | .prefixed => .prefixed
  | .singleKey => .singleKey
  | .batchKey => .batchKey

def ScheduleSite.extra : ScheduleSite → Option Nat
  | .direct => some 292
  | .singleKey => some 294
  | _ => none

def BorrowSite.region (site : BorrowSite) := [1,2,4,7,site.path.vector]

def sliceServices (checker : PureFn) : Nat → Nat → Option PureFn
  | 5,276 | 6,378 | 7,529 | 19,288 | 20,378 => some checker
  | 5,261 | 5,263 | 5,265 | 5,270 | 5,274 | 5,292
  | 6,340 | 6,343 | 6,367 | 6,371 | 6,375
  | 7,459 | 7,465 | 7,517 | 7,522 | 7,526
  | 19,284 | 19,286 | 19,294 | 20,371 | 20,375 => some derefVec
  | _,_ => none

structure Scheduling (lib : Imports S) (checker : PureFn) : Prop where
  checks : ∀ s : ScheduleSite, ReadOnlyAt lib s.path.method s.path.check checker
  roots : ∀ s : BorrowSite, ReadOnlyAt lib s.path.method s.path.borrow derefVec
  stages : ∀ s : BorrowSite, ReadOnlyAt lib s.path.method s.path.stages derefVec
  layouts : ∀ (s : BorrowSite) j, s.path.layouts = some j →
    ReadOnlyAt lib s.path.method j derefVec
  extra : ∀ (s : ScheduleSite) j, s.extra = some j → ReadOnlyAt lib s.path.method j derefVec

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

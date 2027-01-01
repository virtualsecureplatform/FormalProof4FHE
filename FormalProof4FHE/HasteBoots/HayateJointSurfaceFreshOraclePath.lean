module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVariantCall

@[expose] public section
/-! Recover each public-oracle call from its successful payload extraction. -/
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
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcStore (replace root_eq)
variable {src dst tmp off ty ty' : Nat} {place : Place}
open Loop.Wiring.Prelude (Radix GateSlice)
open Loop (indexAt countWith)
open Parents (Main rotation switching Front)
variable {solo : Bool} {packet : Datum} {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Parents (mainAddress switchAddress atCell Pass)
open NativeRootMessage (Digest)
variable {bank : Bool → List Digest} {ds : List Digest} {front : Bool}
open Parents (localPointer transfer Slicing)
variable {pre : Bool} {m₀ : Heap}
variable {pcs : List Nat} {id : Nat}
open HayateRustUllbcRelocate (pop pop_push addr_inverse value_inverse)
variable {param : Addr} {out : Datum} {r₀ : RosterMethods}
open HayateRustUllbc (Invocation)
open HayateRustUllbcCall (resolve)
open HayateRustUllbcExit (leave)
open HayateRustUllbcEval (tagOrBits)
variable {inv : Invocation} {child : Child S} {current written : Heap}
    {input : Datum} {op : ResultOp} {fromTag toTag : Nat}
def ScheduleSite.oracleResultSlot (s : ScheduleSite) :=
  s.columnsSlot + if s.rotation then 3 else 2

def ScheduleSite.oracleFlow (s : ScheduleSite) := if s.rotation then 137 else 593

def ScheduleSite.oracleMap : ScheduleSite → Nat
  | .direct => 118
  | .fused => 123
  | .prefixed => 160
  | _ => 0

def ScheduleSite.oracleBranch : ScheduleSite → Nat
  | .direct => 119
  | .fused => 127
  | .prefixed => 162
  | .singleKey => 124
  | .batchKey => 69

def ScheduleSite.oracleTest : ScheduleSite → Nat
  | .direct => 120
  | .fused => 131
  | .prefixed => 164
  | .singleKey => 127
  | .batchKey => 70

def ScheduleSite.oracleExtract : ScheduleSite → Nat
  | .direct => 121
  | .fused => 133
  | .prefixed => 166
  | .singleKey => 128
  | .batchKey => 71

def ScheduleSite.oracleOps (s : ScheduleSite) :=
  (if s.rotation then [s.oracleMap] else []) ++ [s.oracleBranch]

def ScheduleSite.oraclePrior (s : ScheduleSite) : Incoming := fun pc =>
  if pc = s.oracleExtract then some s.oracleTest
  else if pc = s.oracleTest then some s.oracleBranch
  else if pc = s.oracleBranch then some (if s.rotation then s.oracleMap else s.oraclePc)
  else if s.rotation && pc == s.oracleMap then some s.oraclePc
  else none

set_option maxHeartbeats 72000000 in
theorem oracle_prior (s : ScheduleSite) :
    uniqueFrom s.path.method s.oraclePrior = true := by cases s <;> decide +kernel

theorem oracle_path (hit : Before lib s.path.method s.oracleExtract origin after) :
    ∃ m m' m'', Before lib s.path.method s.oraclePc origin m ∧
      Transition lib s.path.method s.oraclePc m m' ∧ Walk lib s.path.method s.oracleOps m' m'' ∧
      Transition lib s.path.method s.oracleTest m'' after := by
  obtain ⟨m,prior,path⟩ := hit.segment (srcPC := s.oraclePc)
    (pcs := s.oraclePc :: (s.oracleOps ++ [s.oracleTest])) (oracle_prior s) (by cases s <;> decide)
    (by cases s <;> rfl)
  obtain ⟨_,start,rest⟩ := path.uncons
  obtain ⟨_,ops,test⟩ := rest.split
  exact ⟨_,_,_,prior,start,ops,test.single⟩

set_option maxHeartbeats 22000000 in
theorem oracle_transfer (path : Walk lib s.path.method s.oracleOps mem after) :
    Transfers (oracleTag s.rotation) s.oracleFlow (mem (.localSlot s.oracleResultSlot))
      (after (.localSlot (s.columnsSlot + 1))) := by
  cases s
  case direct =>
    obtain ⟨mid,map,rest⟩ := path.uncons
    exact Transfers.trans (midTag := 138) (raw := mid (.localSlot 136))
      (transfer_step map (by decide +kernel) (by decide +kernel))
      (transfer_step rest.single (by decide +kernel) (by decide +kernel))
  case fused =>
    obtain ⟨mid,map,rest⟩ := path.uncons
    exact Transfers.trans (midTag := 138) (raw := mid (.localSlot 173))
      (transfer_step map (by decide +kernel) (by decide +kernel))
      (transfer_step rest.single (by decide +kernel) (by decide +kernel))
  case prefixed =>
    obtain ⟨mid,map,rest⟩ := path.uncons
    exact Transfers.trans (midTag := 138) (raw := mid (.localSlot 193))
      (transfer_step map (by decide +kernel) (by decide +kernel))
      (transfer_step rest.single (by decide +kernel) (by decide +kernel))
  all_goals exact transfer_step path.single (by decide +kernel) (by decide +kernel)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

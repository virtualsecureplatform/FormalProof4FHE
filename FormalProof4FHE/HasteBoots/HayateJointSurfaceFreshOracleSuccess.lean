module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOraclePath

@[expose] public section
/-! An extracted vector forces a successful nested call, even with arbitrary mapped diagnostics. -/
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
theorem oracle_success
    (ops : Walk lib s.path.method s.oracleOps mem m₁)
    (test : Transition lib s.path.method s.oracleTest m₁ m₂)
    (extract : Transition lib s.path.method s.oracleExtract m₂ after) :
    tagOrBits (mem (.localSlot s.oracleResultSlot)) = some 0 ∧
    ∀ param ptr n, mem (.localSlot s.oracleResultSlot) = OracleResult s.rotation param ptr n →
      after (.localSlot s.columnsSlot) = columnVector param ptr n := by
  rcases oracle_transfer ops with ⟨v,called,branch⟩ | ⟨err,branch⟩
  · constructor
    · rw [called]
      rfl
    intro param ptr n matchResult
    rw [called,OracleResult] at matchResult
    cases matchResult
    have hold : m₂ (.localSlot (s.columnsSlot + 1)) =
        .data s.oracleFlow (some 0) [columnVector param ptr n] := by
      apply test.observed
      intro x gas depth
      rw [←overwrite branch]
      cases s <;> rfl
    apply extract.observed
    intro x gas depth
    rw [←overwrite hold]
    cases s <;> rfl
  have hold : m₂ (.localSlot (s.columnsSlot + 1)) = .data s.oracleFlow (some 1) [err] := by
    apply test.observed
    intro x gas depth
    rw [←overwrite branch]
    cases s <;> rfl
  obtain ⟨p,_,_,valid,pc,rfl,_⟩ := extract
  have exec : (source s.path.method s.oracleExtract).bind
      (fun b => localSteps b.body p.mem) = some p.middle := by
    rw [←pc,valid.hit,Option.bind_some,valid.localRun]
  rw [←overwrite hold] at exec
  have no : (source s.path.method s.oracleExtract).bind
      (fun b => localSteps b.body (replace p.mem (.localSlot (s.columnsSlot + 1))
        (.data s.oracleFlow (some 1) [err]))) = none := by cases s <;> rfl
  rw [no] at exec
  contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

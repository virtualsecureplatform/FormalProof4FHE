module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitOrdinalBind

@[expose] public section
/-! Check where the slot-commitment vector is initialized, extended and returned. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace away root_eq)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 44000
namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps Sends Nested Before)
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (Walk Transition)
variable {α S : Type} {i j k n d r size tx ℓ : Nat}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {origin mem post after taken middle : Heap} {xs rows slots : List Datum}
    {a₀ : Addr} {cell : Datum}
variable {src dst fn u v h t off : Nat}
open Parents (apart reborrow)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcRelocate (map_eq)
open Loop (outgoing outgoing_step)
variable {fuel depth s : Nat} {x y : S} {ans : Reply}
    {ev : Receipt} {p : Passage S} {ps : List (Passage S)} {pc : Option Nat}
    {rule : Nat → Heap → Nat → Prop}

def vectorPass (j : Nat) := j != 0 && j != 19 && j != 20 && plainBlock [3] 62 j

def vectorEdge (j k : Nat) :=
  (k == 20) == (j == 19) && (j == 0 || j == 19 || j == 20 || vectorPass j)

theorem vector_edges : edgeChecks 62 vectorEdge = true := by decide +kernel

theorem vector_return (valid : p.Valid (handler lib fuel depth) lib.cleanup 62)
    (exits : p.next = none) : p.number = 9 := by
  have atEnd : (methods 62).blocks.all (fun b =>
      !(outgoing (methods 62) b).contains 0 || b.number == 9) = true := by decide +kernel
  have step := outgoing_step valid (by decide) (fun _ h => by contradiction)
  rw [exits,nextPC] at step
  have ok := List.all_eq_true.mp atEnd p.code (List.mem_of_find?_eq_some valid.project)
  have found := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  rw [List.contains_iff_mem.mpr step,Bool.not_true,Bool.false_or,beq_iff_eq,←found] at ok
  exact ok

def emptySources : PureFn := fun _ _ => some (.vector [])

def pushSources (mem : Heap) : List Datum → Option Reply
  | [.pointer addr none,v] => do
    let .vector xs ← addr.load mem | none
    return ⟨.tuple [],[.update (.arg 0) (.vector (xs ++ [v]))]⟩
  | _ => none

theorem push_admissible (ok : pushSources mem xs = some ans) :
    Cells.Admissible mem xs ans.changes := by
  unfold pushSources at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  cases ok
  exact Cells.one rfl

structure VectorMethods (lib : Imports S) : Prop where
  iter : IterSetup lib
  empty : ReadOnlyAt lib 62 0 emptySources
  stable : ∀ j, vectorPass j = true → ImportAt lib 62 j false [3]
  output : ImportAt lib 62 19 false [3,34]
  append : ∀ x m q ans y, lib.foreign 62 20 x m q = some (ans,y) →
    pushSources m q.values = some ans


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

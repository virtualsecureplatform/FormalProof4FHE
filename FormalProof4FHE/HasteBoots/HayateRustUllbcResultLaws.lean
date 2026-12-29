module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcResult

@[expose] public section
/-!
# Derive success and payload facts through the core Result combinators
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcResultLaws

open HayateRustSource (sourceBody siteHooks releaseLayout count resultImplementation ResultOp)
open HayateRustUllbc (BasicBlock Invocation Target Operand)
open HayateRustUllbcCall (Function Request Reply prepare)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcExit (checked success Dispose)
open HayateRustUllbcDriver (Handler Receipt invoke answer)
open HayateRustUllbcStack (Imports Child handler children)
open HayateRustUllbcResult
open HayateRustUllbcBranchReads (present)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n u : Nat} {bb : BasicBlock} {inv : Invocation}
    {req : Request} {mem after out : Heap} {s t : S} {ev : Option Receipt}
variable {op : ResultOp} {f : Payload} {lib : Imports S} {cleanup : Dispose}
    {fuel depth id : Nat}
variable {x v err : Datum} {xs : List Datum}
theorem no_error (ok : success x = true) : failed x = false := by
  unfold success at ok
  split at ok
  · rfl
  contradiction
theorem shape {r : Except Datum Datum} (seen : unpack i x = some r) :
    match r with
    | .ok a => success x = true ∧ x = .data i (some 0) [a]
    | .error e => failed x = true ∧ x = .data i (some 1) [e] := by
  unfold unpack at seen
  split at seen
  · rename_i decl a
    split at seen
    · rename_i valid
      obtain ⟨v,used,rfl⟩ := Option.map_eq_some_iff.mp seen
      have eq := present used
      refine ⟨?_,by rw [valid.1,eq]⟩
      rw [success,valid.2,used]
      rfl
    contradiction
  · rename_i decl e
    split at seen
    · rename_i valid
      obtain ⟨v,used,rfl⟩ := Option.map_eq_some_iff.mp seen
      exact ⟨rfl,by rw [valid.1,present used]⟩
    contradiction
  contradiction

theorem error_output (got : transform f id mem op xs (.error err) = some v) :
    failed v = true := by
  unfold transform at got
  split at got <;> try contradiction
  all_goals try dsimp only at got
  all_goals try split at got
  all_goals first
    | cases got; rfl
    | obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp got
      cases eq
      rfl
theorem residual {convert : Bool} {args : List Datum}
    (got : eval f id (.residual i j convert) mem args = some v) :
    failed v = true := by
  cases args with
  | nil => contradiction
  | cons _ xs =>
    rw [eval] at got
    obtain ⟨r,_,ok⟩ := Option.bind_eq_some_iff.mp got
    cases r with
    | ok => cases xs <;> contradiction
    | error => exact error_output ok

theorem reflected (got : eval f id op mem (x :: xs) = some v)
    (normal : failed v = false) : success x = true := by
  rw [eval] at got
  obtain ⟨r,read,ok⟩ := Option.bind_eq_some_iff.mp got
  cases r with
  | ok => exact (shape read).1
  | error => rw [error_output ok] at normal; contradiction

theorem expect (got : eval f id (.expect i) mem (x :: xs) = some v) :
    success x = true ∧ x = .data i (some 0) [v] := by
  rw [eval] at got
  obtain ⟨r,read,ok⟩ := Option.bind_eq_some_iff.mp got
  cases r with
  | error => unfold transform at ok; split at ok <;> contradiction
  | ok a =>
    cases xs with
    | nil => contradiction
    | cons _ rest =>
      cases rest with
      | cons => contradiction
      | nil =>
        have eq : a = v := Option.some.inj ok
        subst a
        exact shape read
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcResultLaws

module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcExecute

@[expose] public section
/-!
# Global declarations survive every normal ULLBC statement
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcReadOnly

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcRvalue (step evaluate assign borrow binary)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcStore (write)
open HayateRustUllbcCall (Service invoke resolve)
open HayateRustUllbcExit (Dispose drop readBits leave)
open HayateRustUllbcBlock (call run)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {mem out : Heap} {p : Place} {v : Datum} {k : Nat} {x : Operand} {xs : List Operand}
    {vs : List Datum} {rhs : Value} {md : Operand} {f : BinOp} {st : Step} {ops : List Step}
theorem written (h : write mem p v = some out) (k : Nat) :
    out (.global k) = mem (.global k) := by
  rw [write] at h
  obtain ⟨addr,_,w⟩ := Option.bind_eq_some_iff.mp h
  exact HayateRustUllbcEffects.store_away w (.inr ⟨k,rfl⟩)
theorem moved (h : take mem x = some (v,out)) (k : Nat) :
    out (.global k) = mem (.global k) := by
  rw [take] at h
  obtain ⟨u,_,run⟩ := Option.bind_eq_some_iff.mp h
  cases x with
  | move p =>
    obtain ⟨after,w,eq⟩ := Option.bind_eq_some_iff.mp run
    cases eq
    exact written w k
  | _ => cases run; rfl

theorem operands (h : takeAll mem xs = some (vs,out)) (k : Nat) :
    out (.global k) = mem (.global k) := by
  induction xs generalizing mem vs with
  | nil => cases h; rfl
  | cons x xs ih =>
    obtain ⟨d,after,tail,one,rest,_⟩ := HayateRustUllbcMove.cons h
    exact (ih rest).trans (moved one k)

theorem borrowed (h : borrow mem p md = some (v,out)) (k : Nat) :
    out (.global k) = mem (.global k) := by
  rw [borrow] at h
  obtain ⟨addr,_,run⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨m,after⟩,get,eq⟩ := Option.bind_eq_some_iff.mp run
  have same := moved get k
  simp only at eq
  cases m with
  | tuple xs => cases xs <;> cases eq <;> exact same
  | bits n =>
    cases addr <;> simp only at eq <;> try split at eq
    all_goals cases eq <;> exact same
  | _ => cases eq

theorem calculated {y : Operand} (h : binary mem f x y = some (v,out)) (k : Nat) :
    out (.global k) = mem (.global k) := by
  rw [binary] at h
  obtain ⟨⟨a,left⟩,one,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b,right⟩,two,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact (moved two k).trans (moved one k)
theorem evaluated (h : evaluate mem rhs = some (v,out)) (k : Nat) :
    out (.global k) = mem (.global k) := by
  cases rhs with
  | use => exact moved h k
  | ref | rawShared => exact borrowed h k
  | binary => exact calculated h k
  | discriminant =>
    rw [evaluate] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rfl
  | repeatValue =>
    rw [evaluate] at h
    obtain ⟨⟨_,_⟩,get,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact moved get k
  | cast | aggregate =>
    rw [evaluate] at h
    obtain ⟨⟨_,_⟩,get,eq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq
    first | exact moved get k | exact operands get k

theorem stepped (h : step mem st = some out) (k : Nat) :
    out (.global k) = mem (.global k) := by
  cases st with
  | assign =>
    rw [step,assign] at h
    obtain ⟨⟨_,_⟩,ev,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,w⟩ := Option.bind_eq_some_iff.mp h
    exact (written w k).trans (evaluated ev k)
  | _ => cases h; rfl

theorem statements (h : ops.foldlM step mem = some out) (k : Nat) :
    out (.global k) = mem (.global k) := by
  induction ops generalizing mem with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨after,one,rest⟩ := Option.bind_eq_some_iff.mp h
    exact (ih rest).trans (stepped one k)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcReadOnly

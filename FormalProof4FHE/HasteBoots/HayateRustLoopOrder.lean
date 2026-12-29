module
public import FormalProof4FHE.HasteBoots.HayateRustPaths

@[expose] public section
/-!
# Check callback order across unbounded loop iterations
-/
namespace FormalProof4FHE.HasteBoots.HayateRustLoopOrder

open HayateRustFlow HayateRustSource
open HayateRustPaths (marks letters)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {es : List (Event α)}
/-- Each edge consumes zero or one projected call. A state attached to
    each program counter also specifies a state at a loop back edge. -/
abbrev Step := Nat → Nat → Option Nat

def runs (step : Step) (q : Nat) (word : List Nat) := word.foldlM step q

def check (g : Graph) (step : Step) (state : Nat → Nat) :=
  g.all fun e => runs step (state e.src) (marks e.act) == some (state e.dst)

theorem valid {g : Graph} {step : Step} {state : Nat → Nat} {pc : Nat} {s : Store}
    (ok : check g step state = true) (path : Path g pc s es) :
    runs step (state pc) (es.map Event.letter) = some (state 0) := by
  induction path with
  | halt => rfl
  | @step e s t choose d mem pre tail ih =>
    have one := beq_iff_eq.mp (List.all_eq_true.mp ok e mem)
    unfold runs at one ⊢
    rw [List.map_append,letters,List.foldlM_append,one]
    exact ih

inductive Groups : List Nat → Prop
  | finish : Groups [6]
  | next {xs} (tail : Groups xs) : Groups (1::2::3::4::5::xs)

def slot : Step := fun q l =>
  if q = 1 ∧ l = 6 then some 0
  else if q ≠ 0 ∧ q = l then some (if q = 5 then 1 else q+1)
  else none

def phase : Nat → Nat
  | 0 => 0
  | 13 => 2
  | 15 | 17 => 3
  | 18 | 19 => 4
  | 20 => 5
  | _ => 1

theorem checked : check (library slotDigests.id).code slot phase = true := by decide +kernel

theorem follow {xs : List Nat} {q : Nat}
    (h : runs slot q xs = some 0) :
    (q = 0 ∧ xs = []) ∨ (q = 1 ∧ Groups xs) ∨
      ∃ tl, Groups tl ∧ ((q = 2 ∧ xs = 2::3::4::5::tl) ∨ (q = 3 ∧ xs = 3::4::5::tl) ∨
        (q = 4 ∧ xs = 4::5::tl) ∨ (q = 5 ∧ xs = 5::tl)) := by
  induction xs generalizing q with
  | nil => exact .inl ⟨Option.some.inj h,rfl⟩
  | cons x xs ih =>
    simp only [runs,List.foldlM_cons,slot] at h
    split at h
    next done =>
      obtain ⟨rfl,rfl⟩ := done
      rcases ih (q := 0) h with ⟨_,rfl⟩|⟨h,_⟩|⟨_,_,⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩⟩
      · exact .inr (.inl ⟨rfl,.finish⟩)
      all_goals contradiction
    split at h
    next ok =>
      obtain ⟨nz,rfl⟩ := ok
      split at h
      next five =>
        subst q
        rcases ih (q := 1) h with ⟨h,_⟩|⟨_,tail⟩|⟨_,_,⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩⟩
        · contradiction
        · exact .inr (.inr ⟨_,tail,.inr (.inr (.inr ⟨rfl,rfl⟩))⟩)
        all_goals contradiction
      rcases ih (q := q+1) h with ⟨h,_⟩|⟨h,_⟩|⟨tl,tail,⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩⟩
      · omega
      · omega
      · have : q = 1 := by omega
        exact .inr (.inl ⟨this,by rw [this];exact .next tail⟩)
      · exact .inr (.inr ⟨_,tail,.inl ⟨by omega,by rw [show q = 2 by omega]⟩⟩)
      · exact .inr (.inr ⟨_,tail,.inr (.inl ⟨by omega,by rw [show q = 3 by omega]⟩)⟩)
      exact .inr (.inr ⟨_,tail,.inr (.inr (.inl ⟨by omega,by rw [show q = 4 by omega]⟩))⟩)
    contradiction

theorem slot_groups (h : Accepts (library slotDigests.id).code es) :
    Groups (es.map Event.letter) := by
  obtain ⟨_,path⟩ := h
  rcases follow (valid checked path) with
    ⟨h,_⟩|⟨_,ok⟩|⟨_,_,⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩⟩
  · contradiction
  · exact ok
  all_goals contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustLoopOrder

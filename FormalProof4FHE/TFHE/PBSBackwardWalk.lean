module
public import FormalProof4FHE.TFHE.PBSMarginGates
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Backward
open Triple.Dormant
variable {K Z : Type} (T : K → Z → Z) (B A : K → Z → Prop)

/-- Reverse reachability. Only states satisfying A are permitted
before the first visit to B. -/
def reach : ℕ → K → Z → Prop
  | 0, _, _ => False
  | n+1, k, x => B k x ∨ (A k x ∧ reach n k (T k x))

def move (S : K → Z → Prop) (k : K) (x : Z) :=
  (A k x ∧ ¬B k x) ∧ S k (T k x)

def layer : ℕ → K → Z → Prop
  | 0 => B
  | n+1 => move T B A (layer n)

variable (k : K) (x : Z)

theorem hit (n : ℕ) :
    reach T B A n k x ↔ ∃ j < n, layer T B A j k x := by
  induction n generalizing x with
  | zero => simp [reach]
  | succ n ih =>
    rw [reach]
    constructor
    · intro h
      by_cases hb : B k x
      · exact ⟨0,Nat.zero_lt_succ _,hb⟩
      obtain ⟨ha,h'⟩ := h.resolve_left hb
      obtain ⟨i,hi,he⟩ := (ih _).mp h'
      exact ⟨i+1,Nat.succ_lt_succ hi,⟨ha,hb⟩,he⟩
    rintro ⟨i,hi,h⟩
    cases i with
    | zero => exact Or.inl h
    | succ i =>
      rw [layer,move] at h
      exact Or.inr ⟨h.1.1,(ih _).mpr ⟨i,Nat.lt_of_succ_lt_succ hi,h.2⟩⟩

theorem unique (j l : ℕ) (hj : layer T B A j k x) (hl : layer T B A l k x) : j = l := by
  induction j generalizing l x with
  | zero =>
    cases l with
    | zero => rfl
    | succ l =>
      rw [layer,move] at hl
      exact False.elim (hl.1.2 hj)
  | succ j ih =>
    rw [layer,move] at hj
    cases l with
    | zero => exact False.elim (hj.1.2 hl)
    | succ l =>
      rw [layer,move] at hl
      exact congrArg Nat.succ (ih _ _ hj.2 hl.2)

theorem together (n : ℕ) :
    flag (reach T B A (n+1) k x) =
      flag (reach T B A n k x) + flag (layer T B A n k x) := by
  by_cases hh : reach T B A n k x
  · obtain ⟨i,hi,he⟩ := (hit T B A k x n).mp hh
    have h := (hit T B A k x (n+1)).mpr ⟨i,Nat.lt_succ_of_lt hi,he⟩
    have hf : ¬layer T B A n k x :=
      fun hl => hi.ne (unique T B A k x i n he hl)
    rw [flag_true hh,flag_true h,flag_false hf,add_zero]
  have he : reach T B A (n+1) k x ↔ layer T B A n k x := by
    rw [hit]
    constructor
    · rintro ⟨i,hi,he⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hu|hu
      · exact False.elim (hh ((hit T B A k x n).mpr ⟨i,hu,he⟩))
      exact hu ▸ he
    exact fun h => ⟨n,by omega,h⟩
  rw [he,flag_false hh,zero_add]

theorem start (n : ℕ) :
    flag (reach T B A (n+1) k x) =
      flag (B k x) + flag (move T B A (reach T B A n) k x) := by
  by_cases h : B k x
  · rw [flag_true (show reach T B A (n+1) k x from Or.inl h),
      flag_true h,flag_false (fun hx => hx.1.2 h),add_zero]
  simp [reach,h,move]
end Circuit.Backward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

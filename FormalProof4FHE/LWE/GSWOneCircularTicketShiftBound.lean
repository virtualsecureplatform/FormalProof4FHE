import FormalProof4FHE.LWE.GSWOneCircularIntervalCover
import FormalProof4FHE.LWE.GSWOneCircularNativeColumnFresh

/-! # Additive interval losses and conditional products for public encryption -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TicketShift
open UniformInterval Finset

/-! ## Point probabilities for a centered interval ticket -/

section

variable {q r m n : ℕ} [NeZero q]
local notation "G" => ZMod q
local notation "T" => Fin (2*r+1)
local notation "u" => value q r
local notation "D" => ((2:ℝ)*r+1)

def hit {X : Type} [DecidableEq X] (x y : X) : ℝ := if x = y then 1 else 0

theorem hit_range {X : Type} [DecidableEq X] (x y : X) : hit x y ∈ Set.Icc (0:ℝ) 1 := by
  unfold hit
  split <;> simp

theorem hit_symm {X : Type} [DecidableEq X] (x y : X) : hit x y = hit y x := by
  simp only [hit,eq_comm]

theorem hit_at {X : Type} [DecidableEq X] (f : T → X) (hf : Function.Injective f) (i : T) :
    (𝔼 a, hit (f a) (f i)) = 1 / D := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [hit,hf.eq_iff]

theorem hit_le {X : Type} [DecidableEq X] (f : T → X) (hf : Function.Injective f) (x : X) :
    (𝔼 a, hit (f a) x) ≤ 1 / D := by
  by_cases h : ∃ i, f i = x
  · obtain ⟨i,rfl⟩ := h
    exact (hit_at f hf i).le
  push Not at h
  simp only [hit,h,ite_false,expect_const univ_nonempty]
  positivity

theorem inject (h : 2*r+1 ≤ q) : Function.Injective u := by
  intro i j hij
  have hv := congrArg ZMod.val (sub_left_inj.mp hij : (i.val : G) = j.val)
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le h),ZMod.val_natCast_of_lt (j.isLt.trans_le h)] at hv
  exact Fin.ext hv

theorem contains (a : ℤ) (ha : a.natAbs ≤ r) : ∃ i : T, u i = (a : G) := by
  let i : T := ⟨(a+r).toNat,by omega⟩
  have he : (i.val : ℤ) - r = a := by
    simp only [i]
    omega
  refine ⟨i,?_⟩
  simpa only [Int.cast_sub,Int.cast_natCast,value] using congrArg (fun x : ℤ ↦ (x : G)) he

theorem hit_value (h : 2*r+1 ≤ q) (a : ℤ) (ha : a.natAbs ≤ r) :
    (𝔼 i : T, hit (u i) (a : G)) = 1 / D := by
  obtain ⟨i,hi⟩ := contains (q := q) a ha
  rw [← hi,hit_at _ (inject h)]

end

/-! ## Translating an interval inside a bounded real test -/

section

variable {q r m n : ℕ} [NeZero q]
local notation "G" => ZMod q
local notation "T" => Fin (2*r+1)
local notation "u" => value q r
local notation "D" => ((2:ℝ)*r+1)

/-- Rotating the tickets by one leaves a single boundary term. -/
theorem step (f : G → ℝ) {c : ℝ} (hf : ∀ z, f z ∈ Set.Icc 0 c) (a : G) :
    |(𝔼 i : T, f (u i + (a+1))) - 𝔼 i : T, f (u i + a)| ≤ c / D := by
  let ρ := finRotate (2*r+1)
  have he : (𝔼 i : T, f (u i + a)) = 𝔼 i : T, f (u (ρ i) + a) :=
    (Fintype.expect_equiv ρ (fun i ↦ f (u (ρ i) + a)) (fun i ↦ f (u i + a)) (fun _ ↦ rfl)).symm
  rw [he,← expect_sub_distrib,Fintype.expect_eq_sum_div_card,abs_div]
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    abs_of_pos (show 0 < D by positivity)]
  rw [Finset.sum_eq_single (Fin.last (2*r))]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact abs_sub_le_iff.mpr ⟨sub_le_self _ (hf _).1 |>.trans (hf _).2,
      sub_le_self _ (hf _).1 |>.trans (hf _).2⟩
  · intro i _ hi
    rw [show u (ρ i) = 1 + u i from value_rotate_of_ne_last q r i hi,
      add_comm 1,add_assoc,add_comm 1,sub_self]
  · simp

theorem shift_nat (f : G → ℝ) {c : ℝ} (hf : ∀ z, f z ∈ Set.Icc 0 c) (a : G) (j : ℕ) :
    |(𝔼 i : T, f (u i + (a+j))) - 𝔼 i : T, f (u i + a)| ≤ j*c / D := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,← add_assoc]
    refine (abs_sub_le _ (𝔼 i : T, f (u i + (a+j))) _).trans ?_
    refine (add_le_add (step f hf _) ih).trans_eq ?_
    push_cast
    ring

theorem shift (f : G → ℝ) {c : ℝ} (hf : ∀ z, f z ∈ Set.Icc 0 c) (a : ℤ) :
    |(𝔼 i : T, f (u i + (a:G))) - 𝔼 i : T, f (u i)| ≤ a.natAbs*c / D := by
  rcases le_total 0 a with h|h
  · have he := shift_nat (r := r) f hf 0 a.natAbs
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg h] at he
    simpa only [zero_add,add_zero] using he
  · have he := shift_nat (r := r) f hf a a.natAbs
    have ha : (a:G) + (a.natAbs:G) = 0 := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h,Int.cast_neg,add_neg_cancel]
    rw [abs_sub_comm]
    simpa only [ha,add_zero] using he

end

/-! ## Independent repetitions with shared side information -/

section

variable {X I Y O : Type} [Fintype X] [Fintype I] [Nonempty I] {n : ℕ}

def patch (s : Finset (Fin n)) (p q : Fin n → X → I → Y)
    (x : X) (a : Fin n → I) (i : Fin n) := if i ∈ s then p i x (a i) else q i x (a i)

/-- A single conditional comparison per coordinate suffices, even
when the same side information is retained by every call. -/
theorem product (measure : O → ℝ) (p q : Fin n → X → I → Y) {ε : ℝ}
    (h : ∀ i (K : X → Y → O),
      |(𝔼 x, 𝔼 a, measure (K x (p i x a))) -
        𝔼 x, 𝔼 a, measure (K x (q i x a))| ≤ ε)
    (F : X → (Fin n → Y) → O) :
    |(𝔼 x, 𝔼 a : Fin n → I, measure (F x (fun i ↦ p i x (a i)))) -
      𝔼 x, 𝔼 a : Fin n → I, measure (F x (fun i ↦ q i x (a i)))| ≤ n*ε := by
  let P (s : Finset (Fin n)) := 𝔼 x, 𝔼 a, measure (F x (patch s p q x a))
  suffices ∀ s : Finset (Fin n), |P s - P ∅| ≤ (s.card:ℝ)*ε by
    have hp (x : X) (a : Fin n → I) : patch univ p q x a = fun i ↦ p i x (a i) := by
      funext i
      simp [patch]
    have hq (x : X) (a : Fin n → I) : patch ∅ p q x a = fun i ↦ q i x (a i) := by
      funext i
      simp [patch]
    simpa [P,hp,hq] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hu (x : X) (a : Fin n → I) (z : I) :
        patch (insert i s) p q x (Function.update a i z) =
          Function.update (patch s p q x a) i (p i x z) ∧
        patch s p q x (Function.update a i z) =
          Function.update (patch s p q x a) i (q i x z) := by
      constructor <;> funext j <;> by_cases hj : j = i
      all_goals simp [patch,hj,hi]
    have he (t : Finset (Fin n)) :
        P t = 𝔼 a : Fin n → I, 𝔼 x, 𝔼 z, measure (F x (patch t p q x (Function.update a i z))) := by
      rw [expect_comm]
      exact expect_congr rfl fun x _ ↦
        (NativeColumn.update_mean i (fun a ↦ measure (F x (patch t p q x a)))).symm
    have hs : |P (insert i s) - P s| ≤ ε := by
      rw [he,he,← expect_sub_distrib]
      refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun a _ ↦ ?_)
      simp only [(hu _ _ _).1,(hu _ _ _).2]
      exact h i (fun x y ↦ F x (Function.update (patch s p q x a) i y))
    refine (abs_sub_le _ (P s) _).trans ((add_le_add hs ih).trans_eq ?_)
    rw [card_insert_of_notMem hi]
    push_cast
    ring

end

section

variable {q r m n : ℕ} [NeZero q]
local notation "G" => ZMod q
local notation "T" => Fin (2*r+1)
local notation "u" => value q r
local notation "D" => ((2:ℝ)*r+1)
local notation "E" => Fin m → Fin (2*r+1)

theorem shift_table {O : Type} (measure : O → ℝ) (h : ∀ x, measure x ∈ Set.Icc 0 1)
    (F : (Fin m → G) → O) {B : ℕ} (d : Fin m → ℤ) (hd : ∀ i, (d i).natAbs ≤ B) :
    |(𝔼 e : E, measure (F (IntervalCover.errors r e + fun i ↦ (d i:G)))) -
      𝔼 e : E, measure (F (IntervalCover.errors r e))| ≤ m * (B / D) := by
  let left (i : Fin m) (_ : Unit) (a : T) := u a + (d i : G)
  let right (_ : Fin m) (_ : Unit) (a : T) := u a
  have he (i : Fin m) (K : Unit → G → O) :
      |(𝔼 x, 𝔼 a, measure (K x (left i x a))) - 𝔼 x, 𝔼 a, measure (K x (right i x a))| ≤
        B / D := by
    have hv := shift (r := r) (fun y ↦ measure (K () y)) (fun _ ↦ h _) (d i)
    simp only [mul_one] at hv
    have hw := hv.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hd i)) (by positivity))
    simpa [left,right] using hw
  simpa only [left,right,expect_const univ_nonempty] using!
    product measure left right he (fun _ ↦ F)

end

end FormalProof4FHE.LWE.GSWOneCircular.TicketShift

import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveSecurity

/-! # Adaptive selection of small sets after a two-universal hash -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Adaptive
open LeftoverHash BoundedMoment

variable {S X Y : Type} [Fintype S] [Fintype Y] [DecidableEq Y]
    (h : S → X → Y)
local notation "m" => (Fintype.card Y : ℝ)
local notation "d" => (Fintype.card S : ℝ)

noncomputable def mass (A : Finset X) (s : S) (y : Y) :=
  ∑ x ∈ A, if h s x = y then (1:ℝ) else 0

omit [Fintype S] in
theorem total (A : Finset X) (s : S) : ∑ y, mass h A s y = A.card := by
  unfold mass
  rw [Finset.sum_comm]
  simp

omit [Fintype S] in
theorem pairs (A : Finset X) (s : S) :
    ∑ y, (mass h A s y)^2 =
      ∑ x ∈ A, ∑ z ∈ A, if h s x = h s z then (1:ℝ) else 0 := by
  simp only [mass,sq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp [eq_comm]

variable (hh : IsTwoUniversal S X Y h)
include hh in
theorem pair_bound (A : Finset X) :
    m * (∑ s, ∑ y, (mass h A s y)^2) ≤
      d * ((A.card:ℝ)^2 + m * A.card) := by
  simp_rw [pairs]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine le_trans (b := ∑ _x ∈ A, d * (A.card + m)) ?_ (by
    simp only [Finset.sum_const,nsmul_eq_mul]; exact le_of_eq (by ring))
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine le_trans (b := ∑ z ∈ A, (d + if z = x then m*d else 0)) ?_ (by
    simp [Finset.sum_add_distrib,hx]; exact le_of_eq (by ring))
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases he : z = x
  · subst z
    simp only [ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact le_add_of_nonneg_left (by positivity)
  rw [ite_eq_right he,add_zero,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,mul_comm]
  exact_mod_cast hh x z (Ne.symm he)

noncomputable def deviation (A : Finset X) (s : S) (y : Y) :=
  (m * mass h A s y - A.card)^2

include hh in
theorem variance (A : Finset X) :
    (∑ s, ∑ y, deviation h A s y) ≤ d * m^2 * A.card := by
  have he (s : S) : (∑ y, deviation h A s y) =
      m^2 * (∑ y, (mass h A s y)^2) - m * (A.card:ℝ)^2 := by
    simp only [deviation,sub_sq,mul_pow,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (pair_bound h hh A) (Nat.cast_nonneg (α := ℝ) (Fintype.card Y))]


variable (L : Finset (Finset X)) (pick : S → Y → Finset X)
    (hl : ∀ s y, pick s y ∈ L) (b : ℝ) (hb : 0 < b)
    (hc : ∀ A ∈ L, (A.card:ℝ) ≤ b)

include hh hl hb hc in
theorem chosen_sum [Nonempty Y] :
    (∑ s, ∑ y, mass h (pick s y) s y) ≤ d * (2*b + L.card * m) := by
  have hd (s : S) (y : Y) : b * m * mass h (pick s y) s y ≤
      2*b^2 + ∑ A ∈ L, deviation h A s y := by
    refine le_trans ?_ (add_le_add le_rfl (Finset.single_le_sum
      (f := fun A ↦ deviation h A s y) (fun _ _ ↦ sq_nonneg _) (hl s y)))
    unfold deviation
    have ha := hc _ (hl s y)
    nlinarith only [sq_nonneg b,
      sq_nonneg (m * mass h (pick s y) s y - (pick s y).card - b / 2),
      mul_le_mul_of_nonneg_left ha hb.le]
  have ht : (∑ s, ∑ y, ∑ A ∈ L, deviation h A s y) ≤ L.card * (d * m^2 * b) := by
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Y)) (t := L)]
    rw [Finset.sum_comm,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun A ha ↦ (variance h hh A).trans
      (mul_le_mul_of_nonneg_left (hc _ ha) (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < b * m by positivity)
  simp only [Finset.mul_sum]
  refine (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun y _ ↦ hd s y).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linarith only [ht]

variable [Fintype X] [DecidableEq X] [Nonempty S] [Nonempty X] [SampleableType S] [SampleableType X]

include hh hl hb hc in
theorem chosen [Nonempty Y] :
    (expectation ($ᵗ S) fun s ↦ expectation ($ᵗ X) fun x ↦
      if x ∈ pick s (h s x) then (1:ℝ) else 0) ≤
        (2*b + L.card * m) / Fintype.card X := by
  have he (s : S) : (∑ x, if x ∈ pick s (h s x) then (1:ℝ) else 0) =
      ∑ y, mass h (pick s y) s y := by
    have hm (y) : mass h (pick s y) s y = ∑ x,
        if x ∈ pick s y then (if h s x = y then (1:ℝ) else 0) else 0 := by
      rw [← Finset.sum_filter]
      simp [mass]
    simp_rw [hm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single (h s x)]
    · simp
    · intro y _ hn
      simp [Ne.symm hn]
    simp
  simp_rw [SquaredBias.expectation_uniform_eq_sum_div,he,← Finset.sum_div]
  rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    ((chosen_sum h hh L pick hl b hb hc).trans_eq (mul_comm _ _)) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Adaptive

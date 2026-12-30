import FormalProof4FHE.LWE.GSWOneCircularSeedMenuSecurity

/-! # Fixed-input comparison using a shuffled short secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UniversalShuffle
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open TriangleCenter (yes)
open FreeSet (aux)

open SeedEnvelope (original blank)

open TriangleShuffle (reader shuffle masks cut apply_draw)
open TriangleCenter (center)
open FirstMask (draw)
open SignedError (signs)
open Parity (combine)

/-! ## Uniform control of both stored scores after changing the short secret -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "cost" => IntervalTriangle.cost k
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "M" => count k

noncomputable def idealError (X : Tr) := 𝔼 r : Ks, blank k (shuffle b r X)
noncomputable def maskError (A : As) := 𝔼 r : Ks, original k (masks b r A)

theorem ideal_at (X : Tr) (F : offer) :
    |yes (reader k F X) - score fair F| ≤ idealError k X := by
  rw [TriangleShuffle.formula]
  refine le_trans ?_ ((Finset.abs_expect_le _ _).trans
    (Finset.expect_le_expect fun r _ ↦ SeedEnvelope.fair_at k (shuffle b r X) F))
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]

theorem genuine_at (he : B ≤ v) (A : As) (s : Ks) (f : Ys)
    (hf : ∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ B) (F : offer) :
    |yes (reader k F (draw s (f + Triangle.signal b s) A)) - score honest F|
      ≤ cost + maskError k A := by
  have ht : (𝔼 r : Ks, center k F (combine s r)) = score honest F := by
    rw [← TriangleCenter.mean]
    exact Fintype.expect_equiv (Parity.flipBy s) _ _ fun _ ↦ rfl
  rw [TriangleShuffle.formula,← ht,← Finset.expect_sub_distrib,maskError]
  conv_rhs => lhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty cost]
  rw [← Finset.expect_add_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun r _ ↦ ?_)
  rw [apply_draw]
  exact SeedEnvelope.honest_at k he (masks b r A) (combine s r)
    (signs (cut r) f) (fun i ↦ (TriangleShuffle.error r f i).le.trans (hf i)) F

theorem ideal_positive (X : Tr) : 0 ≤ idealError k X :=
  Finset.expect_nonneg fun _ _ ↦ RecycleVariance.positive _ _

theorem mask_positive (A : As) : 0 ≤ maskError k A :=
  Finset.expect_nonneg fun _ _ ↦ RecycleVariance.positive _ _

theorem ideal_mass :
    4 * (𝔼 X : Tr, (idealError k X)^2) ≤
      (M:ℝ)^2 * (Fintype.card (Recycle.Col v d) / (2:ℝ)^n) := by
  refine (mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun X _ ↦ Tangent.mean_square
    (fun r : Ks ↦ blank k (shuffle b r X))) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [Finset.expect_comm,Finset.mul_expect]
  refine Finset.expect_le Finset.univ_nonempty fun r _ ↦ ?_
  have hh := Fintype.expect_equiv (shuffle b r)
    (fun X ↦ (blank k (shuffle b r X))^2) (fun X ↦ (blank k X)^2) fun _ ↦ rfl
  rw [hh]
  exact SeedEnvelope.blank_cost k

theorem mask_mass :
    4 * (𝔼 A : As, (maskError k A)^2) ≤
      (M:ℝ)^2 * (Fintype.card (Recycle.Vec v d) / (2:ℝ)^n) := by
  refine (mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun A _ ↦ Tangent.mean_square
    (fun r : Ks ↦ original k (masks b r A))) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [Finset.expect_comm,Finset.mul_expect]
  refine Finset.expect_le Finset.univ_nonempty fun r _ ↦ ?_
  have hh := Fintype.expect_equiv (masks b r)
    (fun A ↦ (original k (masks b r A))^2) (fun A ↦ (original k A)^2) fun _ ↦ rfl
  rw [hh]
  exact SeedEnvelope.original_cost k

end

/-! ## Paying for only the valid samples on one branch -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "Ks" => Bits (aux k)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "cost" => IntervalTriangle.cost k

def Valid (X : Tr) :=
  ∃ (s : Ks) (f : Ys), (∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ B) ∧
    draw s (f + Triangle.signal b s) X.1 = X

noncomputable def mark (X : Tr) : ℝ := if Valid k X then 1 else 0
noncomputable def value (F : offer) (X : Tr) :=
  (yes (reader k F X) - score fair F)^2

theorem cost_pos : 0 ≤ cost := by
  unfold IntervalTriangle.cost NativeTriangle.realCost Reduction.loss Recycle.cost
  positivity

theorem close {x y z e : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (he : |x - y| ≤ e) :
    (y-z)^2 ≤ (x-z)^2 + 2 * e := by
  have hp : |(y-z)+(x-z)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]
  rw [← sub_le_iff_le_add']
  rw [show (y-z)^2 - (x-z)^2 = ((y-z)+(x-z))*(y-x) by ring]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_sub_comm y]
  exact mul_le_mul hp he (abs_nonneg _) (by norm_num)

theorem honest_step (he : B ≤ v) (F : offer) (X : Tr) :
    (TriangleWeak.gap k F)^2 * mark k X ≤
      value k F X + 2 * (cost + maskError k X.1) := by
  unfold mark
  split
  next h =>
    obtain ⟨s,f,hf,heq⟩ := h
    have hc := genuine_at k he X.1 s f hf F
    rw [heq] at hc
    rw [mul_one,TriangleWeak.gap,sq_abs]
    exact close (VoteCurve.unit _) (VoteCurve.unit _) (VoteCurve.unit _) hc
  rw [mul_zero]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num)
    (add_nonneg (cost_pos k) (mask_positive k _)))

theorem ideal_step (F : offer) (X : Tr) : value k F X ≤ idealError k X := by
  have hp := ideal_at k X F
  have hh := VoteCurve.unit (reader k F X)
  have hf : score fair F ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  have he : |yes (reader k F X) - score fair F| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hh.1,hh.2,hf.1,hf.2]
  rw [value,← sq_abs]
  exact (pow_le_of_le_one (abs_nonneg _) he (by decide : 2 ≠ (0:ℕ))).trans hp

noncomputable def chance (P : ProbComp Tr) := expectation P (mark k)
noncomputable def price (P : ProbComp Tr) := expectation P fun X ↦ maskError k X.1
noncomputable def reference (P : ProbComp Tr) := expectation P (idealError k)
noncomputable def second (P : ProbComp Tr) (F : offer) := expectation P (value k F)

theorem integrate {V : Type} [Fintype V] (P : ProbComp V) {f h₁ : V → ℝ}
    (h : ∀ x, f x ≤ h₁ x) : expectation P f ≤ expectation P h₁ :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

theorem actual (he : B ≤ v) (P : ProbComp Tr) (F : offer) :
    (TriangleWeak.gap k F)^2 * chance k P ≤ second k P F + 2 * (cost + price k P) := by
  have h := integrate P (honest_step k he F)
  rw [expectation_const_mul,expectation_add,expectation_const_mul,
    expectation_add,expectation_const] at h
  exact h

theorem baseline (P : ProbComp Tr) (F : offer) : second k P F ≤ reference k P :=
  integrate P (ideal_step k F)

end

end FormalProof4FHE.LWE.GSWOneCircular.UniversalShuffle

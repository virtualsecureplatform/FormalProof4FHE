import FormalProof4FHE.LWE.GSWOneCircularRepeatedTestsApproximation

/-! # Blocks preserving a positive decision -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StableMeans
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open NativeHints (response body upperPart record observeBody)
open NativeFixedBody (uniform)
open NativeSketch (centered total deviation)
open NativeTag (OnMasks Local)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

open NativeHints (address internal)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (signal_product at_level product)
open NativeSketch (charge residual)
open LabelledBlock (phase translate)


open NativeHints (expose)
open CommonPhase (Signed Term)


open FreshBlockMean (shift)
open StoredAccess (translated)


open RepeatedTests (mean Approx)

/-! ## Recognizing a conditional probability of one by repetition -/

section

variable {I : Type} [Fintype I] {m q : ℕ} {x : ℝ}

def Separated (m : ℕ) (x : ℝ) := x = 1 ∨ 1 ≤ (m:ℝ) * (1-x)

theorem half (hx : 0 ≤ x) (hu : x ≤ 1) (h : 1 ≤ (m:ℝ) * (1-x)) :
    x^m ≤ (1/2:ℝ) := by
  have hp : 2 ≤ (1 + (1-x))^m :=
    le_trans (by linarith : (2:ℝ) ≤ 1 + m*(1-x))
      (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ 1-x) m)
  have he : (1+(1-x)) * x ≤ 1 := by nlinarith [sq_nonneg (1-x)]
  have hz := mul_le_mul_of_nonneg_right hp (pow_nonneg hx m)
  rw [← mul_pow] at hz
  have hh := pow_le_one₀ (mul_nonneg (by linarith : (0:ℝ) ≤ 1+(1-x)) hx) he (n := m)
  linarith

noncomputable def perfect (x : ℝ) : ℝ := if x = 1 then 1 else 0

theorem gap (hx : 0 ≤ x) (hu : x ≤ 1) (h : Separated m x) (k : ℕ) :
    |perfect x - x^(m*k)| ≤ (1/2:ℝ)^k := by
  by_cases he : x = 1
  · simp [perfect,he]
  rw [perfect,ite_eq_right he,zero_sub,abs_neg,abs_of_nonneg (pow_nonneg hx _),pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hx _) (half hx hu (h.resolve_left he)) _

theorem total (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, v i ≤ 1)
    (h : ∀ i, Separated m (v i)) (hq : 1 ≤ q)
    (he : (∑ i, perfect (v i)) = q*x) (k : ℕ) :
    |x - ∑ i, (1/(q:ℝ)) * v i ^ (m*k)| ≤ Fintype.card I * (1/2:ℝ)^k := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hi : 1/(q:ℝ) ≤ 1 := (div_le_self zero_le_one hq')
  have hm : x = ∑ i, (1/(q:ℝ)) * perfect (v i) := by
    rw [← Finset.mul_sum,he,one_div,inv_mul_cancel_left₀ (by linarith : (q:ℝ) ≠ 0)]
  rw [hm,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hg (i : I) (_ : i ∈ Finset.univ) :
      |1/(q:ℝ)*perfect (v i) - 1/(q:ℝ)*v i^(m*k)| ≤ (1/2:ℝ)^k := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/q)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans (gap (hv i) (hu i) (h i) k)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum hg

end

/-! ## A condition needed only at accepting inputs -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k

local notation "Table" => Fin (dimension k) × Fin (dimension k) → ZMod (modulus k)

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

variable {I : Type} [Fintype I] (H : I → Finset (Fin (dimension k)))

def Unchanged (A : Mask) (y : Y) :=
  ∀ v, response k D A (y + shift k T v) = 1

theorem at_zero (A : Mask) (y : Y) (h : Unchanged k T D A y) : response k D A y = 1 := by
  have hz : shift k T 0 = 0 := by
    have he := FreshBlockMean.add k T 0 0
    rw [add_zero] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  simpa only [hz,add_zero] using h 0

theorem all_iff (A : Mask) (y : Y) : mean k T D A y = 1 ↔ Unchanged k T D A y := by
  constructor
  · intro he u
    have h (v : Table) (_ : v ∈ Finset.univ) :
        response k D A (y + shift k T v) ≤ (1:ℝ) :=
      ENNReal.toReal_le_of_le_ofReal (by norm_num)
        (by rw [ENNReal.ofReal_one]; exact probOutput_le_one)
    by_contra hn
    have hl := Finset.expect_lt_expect h ⟨u,Finset.mem_univ _,lt_of_le_of_ne (h u (by simp)) hn⟩
    rw [Finset.expect_const Finset.univ_nonempty] at hl
    exact (ne_of_lt hl) he
  intro hu
  exact (Finset.expect_congr rfl (fun u _ ↦ hu u)).trans
    (Finset.expect_const Finset.univ_nonempty _)

theorem separate {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ A y, response k D A y ≠ 0 → Unchanged k T D A y ∨
      1 ≤ (m:ℝ) * (1 - mean k T D A y)) (A : Mask) (y : Y) :
    Separated m (mean k T D A y) := by
  by_cases hp : ∃ v, response k D A (y + shift k T v) ≠ 0
  · obtain ⟨v,hv⟩ := hp
    have he := h _ _ hv
    rwa [← all_iff,RepeatedTests.invariant] at he
  have hz : mean k T D A y = 0 := Finset.expect_eq_zero (fun v _ ↦
    not_not.mp (fun hn ↦ hp ⟨v,hn⟩))
  right
  simpa only [hz,sub_zero,mul_one,Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hm

noncomputable def hits (A : Mask) (y : Y) :=
  Finset.univ.filter (fun i ↦ Unchanged k (H i) D A y)

/-- The count and gap conditions apply only on positive outcomes. -/
def Stable (m q : ℕ) :=
  ∀ A y, response k D A y ≠ 0 →
    response k D A y = 1 ∧ (hits k D H A y).card = q ∧
    ∀ i, Unchanged k (H i) D A y ∨ 1 ≤ (m:ℝ) * (1 - mean k (H i) D A y)

theorem sum_perfect {m q : ℕ} (h : Stable k D H m q) (A : Mask) (y : Y) :
    (∑ i, perfect (mean k (H i) D A y)) = q * response k D A y := by
  have he : (∑ i, perfect (mean k (H i) D A y)) = (hits k D H A y).card := by
    simp only [perfect,all_iff,← Finset.sum_filter,hits,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  by_cases hp : response k D A y = 0
  · have hn : hits k D H A y = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_
      have hu := at_zero k (H i) D A y (Finset.mem_filter.mp hi).2
      exact zero_ne_one (hp.symm.trans hu)
    simp [hn,hp]
  obtain ⟨hu,hq,_⟩ := h A y hp
  rw [hu,hq,mul_one]

end

end FormalProof4FHE.LWE.GSWOneCircular.StableMeans

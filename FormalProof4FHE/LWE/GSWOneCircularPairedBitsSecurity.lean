import FormalProof4FHE.LWE.GSWOneCircularPairedBitsConditional

/-! # Fresh GSW security from a binary approximation -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedBits

open GSWSelfKey Prediction GSWSampling Security
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open PairedAverage (linked baseline Controlled)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Small width)
open Tangent.Clique.Direct.Reorder.Block (cubic)
open NativeLinearHint (test offset)

open PairedAverage (response)
open StoredParity.Circuit (Circular)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)
open Tangent.Clique.Direct.Reorder.Block (fits)
variable (k : ℕ)
local notation "q" => modulus k
local notation "L" => width k
local notation "vec" => Fin (cubic k) → ZMod (modulus k)
local notation "testK" => Bits (dimension k) → (Fin (dimension k) → ZMod 2) → ZMod 2 → ℝ
local notation "Z" => NativeTranspose.Interior k
local notation "Read" => NativeCoupled.Test k

theorem annihilate (w : vec) : (2^L : ℕ) • w = 0 := by
  funext j
  simp only [Pi.smul_apply,Pi.zero_apply,nsmul_eq_mul]
  rw [show 2^L = q from by unfold modulus; rfl,ZMod.natCast_self,zero_mul]

noncomputable def experiment (E : Z) (F : Read) : testK :=
  total (response k E F) L

noncomputable def bias (E : Z) (F : Read) :=
  |linked (experiment k E F) - baseline (experiment k E F)|

theorem bias_eq (E : Z) (F : Read) : PairedAverage.gap k E F = 2 * bias k E F := by
  rw [PairedAverage.gap,PairedAverage.discrepancy,telescope _ L (annihilate k),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rfl

/-- Independent inputs suffice to measure the approximation error. -/
def Approximable (E : ∀ i, NativeTranspose.Interior i) (F : ∀ i, NativeCoupled.Test i) :=
  ∃ R : ∀ i, Bits (dimension i) → (Fin (dimension i) → ZMod 2) → ZMod 2 → ℝ,
    (∀ᶠ i in atTop, Controlled i (R i)) ∧
    negligible (fun i ↦ ENNReal.ofReal (error (experiment i (E i) (F i)) (R i)))

theorem approximable_iff (E : ∀ i, NativeTranspose.Interior i) (F : ∀ i, NativeCoupled.Test i) :
    Approximable E F ↔
      negligible (fun i ↦ ENNReal.ofReal (conditional (response i (E i) (F i)))) := by
  constructor
  · rintro ⟨R,hr,he⟩
    refine negligible_of_eventuallyLE ?_
      (scaled 2 (negligible_ofReal_add he DiscreteGaussianTail.half_pow_negligible))
    filter_upwards [hr] with i hi
    rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact converse _ _ (annihilate i) _ hi
  intro h
  refine ⟨fun i ↦ plain (response i (E i) (F i)) (width i),
    Eventually.of_forall fun i ↦ plain_controlled i _ _,negligible_of_le ?_ h⟩
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [experiment,plain_error _ _ (annihilate i)]
  exact div_le_self (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)

theorem negligible_of_approx (E : ∀ i, NativeTranspose.Interior i)
    (F : ∀ i, NativeCoupled.Test i) (h : Approximable E F) :
    negligible (fun i ↦ ENNReal.ofReal (PairedAverage.gap i (E i) (F i))) := by
  obtain ⟨R,hr,he⟩ := h
  refine negligible_of_eventuallyLE ?_
    (scaled 2 (negligible_ofReal_add he DiscreteGaussianTail.half_pow_negligible))
  filter_upwards [hr] with i hi
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (estimate _ (width i) (annihilate i) _ hi)

theorem original (hl : Hard cubic) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : Approximable offset (fun i ↦ test i (f i))) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) :=
  NativeSplitHint.original (raise_dimension fits hl) P f hf
    ((PairedAverage.paired_iff hl _ offset _ (NativeLinearHint.efficient P f hf)).mpr
      (negligible_of_approx _ _ h))

theorem circular_iff (hl : Hard cubic) :
    Circular ↔ ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i), Small f P →
      negligible (fun i ↦ ENNReal.ofReal (bias i (offset i) (test i (f i)))) := by
  rw [PairedAverage.circular_iff hl]
  constructor
  · intro h P f hf
    refine negligible_of_le ?_ (h P f hf)
    intro i
    apply ENNReal.ofReal_le_ofReal
    rw [bias_eq]
    exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
  intro h P f hf
  simpa only [bias_eq,Polynomial.eval_ofNat,Nat.cast_ofNat] using scaled 2 (h P f hf)

end FormalProof4FHE.LWE.GSWOneCircular.PairedBits

import FormalProof4FHE.LWE.GSWOneCircularNativeNoisyGame

/-! # The noisy comparison without the secret offset -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeNoisy
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativePad (field field_level mark markBatch mark_stamp message atLevel
  encode freshAt fresh_eq plain avg_prod)
open LeftoverHash (binarySubsetSum)
open NativeBias (iid_average uniform_average)
open TFHE.NoiseBounds

/-! ## Uniformity of the noisy hint after separating the batch -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Half" => (1/2:ℝ)^k
local notation "Label" => Bits (dimension k) → Bits (dimension k)
local notation "D" => base k
local notation "a" => depth k
local notation "m" => length k
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Wires" => HelperEntropy.signals k
local notation "lwe" => Tangent.Twin.fixed (narrow k) (count k)
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))
open IntervalCover.Circuit.Gates.Decode (queryPoly)

def slice (F : Test k) (C : Cmat) (h : V) : Check := fun X ↦ F (X,C,h)

/-- The circuit may be selected separately for each public C and h.
Only its use of the M-column batch is charged. -/
def Fits (F : Test k) (r : ℕ) := ∀ C h, Mixture Wires (slice k F C h) r

def Efficient (F : ∀ i, Test i) (P : Polynomial ℕ) :=
  ∀ i, Fits i (F i) (P.eval i)

def shift (F : Test k) (t : Kp) (C : Cmat) (h : V) : Check :=
  fun X ↦ F (X + markBatch k (masked k t),C,h)

theorem shift_uniform (F : Test k) (t : Kp) (C : Cmat) (h : V) :
    score unif (shift k F t C h) = score unif (slice k F C h) := by
  simp only [Extrapolate.score,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (Equiv.addRight (markBatch k (masked k t))) _ _ fun _ ↦ rfl

theorem shift_real (F : Test k) (x : Label) (η : V) :
    score (fixed k η x) F =
    𝔼 t, 𝔼 C, 𝔼 s, score (lwe s) (shift k F t C (hint k C t (x s) η)) := by
  simp only [Extrapolate.score,fixed,bind_assoc,PartialSearch.event,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    Tangent.Twin.fixed,shift,input,encode]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ ↦ by rw [Finset.expect_comm]

/-- The auxiliary pad stays uniform to a test that also gets an
arbitrary bounded label of t. The shift here is held fixed. -/
theorem uniform_hash {L : Type} [Fintype L] (z : Kp → L)
    (hl : Fintype.card L * 2^((4*scale k)*N + 2*k) ≤ 2^m)
    (F : L → (Cmat) → (V) → ℝ) (hf : ∀ l C y, |F l C y| ≤ 1) (w : V) :
    |(𝔼 t, 𝔼 C, F (z t) C (binarySubsetSum C t + w)) - 𝔼 t, 𝔼 C, 𝔼 y, F (z t) C y| ≤ (1/2:ℝ)^k := by
  let J := fun l C y ↦ F l C (y + w)
  have hv : ∀ l C, (𝔼 y, F l C y) = 𝔼 y, J l C y :=
    fun l C ↦ (Fintype.expect_equiv (Equiv.addRight (w : V))
      (J l C) (F l C) (fun _ ↦ rfl)).symm
  simp_rw [hv]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  change (𝔼 t, |NativeHints.deviation t (J (z t))|) ≤ _
  have hu := NativeHints.labeled z J (fun l C y ↦ hf l C _)
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ (1/2:ℝ)^k)
  refine hu.trans ?_
  have hc : Fintype.card (V) = 2^((4*scale k)*N) := by
    have cv (n d : ℕ) [NeZero d] : Fintype.card (Fin n → ZMod d) = d^n := by
      rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact (cv N D).trans (pow_mul 2 (4*scale k) N).symm
  rw [hc,div_pow,div_pow,one_pow,one_pow,← pow_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [pow_add,mul_comm 2 k,← mul_assoc] at hl
  exact_mod_cast hl

noncomputable def average (F : Test k) (C : Cmat) (y : V) :=
  score unif (slice k F C y)

theorem average_bounded (F : Test k) (C : Cmat) (y : V) :
    |average k F C y| ≤ 1 := by
  rw [average,Extrapolate.score,abs_of_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
  rw [ENNReal.ofReal_one]
  exact probOutput_le_one

theorem avg_prod {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]

theorem uniform_eq (F : Test k) :
    score ($ᵗ Sample k) F = 𝔼 C, 𝔼 y, average k F C y := by
  simp only [average,Extrapolate.score,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    slice]
  rw [avg_prod (X := Obs) (Y := ((Cmat) × (V)))]
  simp_rw [avg_prod (X := (Cmat)) (Y := (V))]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ ↦ by rw [Finset.expect_comm]

noncomputable def separated (F : Test k) (x : Label) (η : V) :=
  𝔼 t, 𝔼 C, 𝔼 s, average k F C (hint k C t (x s) η)

theorem separated_bound (hk : 6 ≤ k) (F : Test k) (x : Label) (η : V) :
    |separated k F x η - score ($ᵗ Sample k) F| ≤ Half := by
  have hf : separated k F x η =
      𝔼 s, 𝔼 t, 𝔼 C, average k F C (hint k C t (x s) η) := by
    conv_rhs => rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun _ _ ↦ by rw [Finset.expect_comm]
  rw [hf,uniform_eq,← Finset.expect_const (ι := Ks) Finset.univ_nonempty
    (𝔼 C, 𝔼 y, average k F C y)]
  refine uniform_average _ _ fun s ↦ ?_
  have h := uniform_hash k (fun _ ↦ ()) (by
    simp only [Fintype.card_unit,one_mul]
    exact Nat.pow_le_pow_right (by decide) (capacity k hk))
    (fun _ ↦ average k F) (fun _ ↦ average_bounded k F) (offset k (x s) η)
  simpa only [Finset.expect_const Finset.univ_nonempty,hint] using h

end

/-! ## Binary LWE suffices when only a polynomial number of offsets can occur -/

section

variable (k : ℕ)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

theorem separates (hl : Hard dimension) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
    ∀ i, ∀ (L : Type) [Fintype L], Fintype.card L ≤ J.eval i →
      ∀ (z : Bits (dimension i) → L) (y : L → Bits (dimension i))
        (F : Test i), Fits i F (P.eval i) → ∀ η,
        |score (fixed i η (y ∘ z)) F - separated i F (y ∘ z) η| ≤ ε i := by
  obtain ⟨ε,hε,ht⟩ := NativePad.short_secure hl (queryPoly P) J
  refine ⟨ε,hε,?_⟩
  intro i L hL hj z y F hf η
  rw [shift_real,separated]
  refine uniform_average _ _ fun t ↦ uniform_average _ _ fun C ↦ ?_
  let K := fun l ↦ shift i F t C (hint i C t (y l) η)
  have hc := ht i L hj z K (fun l ↦
    NativePad.add_gates i P _ (hf C _) (markBatch i (masked i t)))
  simp only [K,shift_uniform] at hc
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans hc

theorem offset_secure (hl : Hard dimension) (P J : Polynomial ℕ) (F : ∀ i, Test i)
    (hf : Efficient F P) (x : ∀ i, Bits (dimension i) → Bits (dimension i))
    (h : ∀ᶠ i in atTop, ∃ (L : Type) (hL : Fintype L), @Fintype.card L hL ≤ J.eval i ∧
      ∃ (z : Bits (dimension i) → L) (y : L → Bits (dimension i)), x i = y ∘ z) :
    negligible (fun i ↦ ENNReal.ofReal
      |score (sample i (x i)) (F i) - score ($ᵗ Sample i) (F i)|) := by
  obtain ⟨ε,hε,ht⟩ := separates hl P J
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hε
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [h,eventually_ge_atTop 6] with i hi hk
  obtain ⟨L,hL,hj,z,y,hz⟩ := hi
  apply ENNReal.ofReal_le_ofReal
  rw [hz,score_eq,← expectation_const (errors i) (score ($ᵗ Sample i) (F i))]
  refine iid_average _ _ _ fun η _ ↦ ?_
  exact (abs_sub_le _ _ _).trans (add_le_add
    (ht i L hj z y (F i) (hf i) η) (separated_bound i hk (F i) _ η))

theorem ordinary (hl : Hard dimension) (P : Polynomial ℕ) (F : ∀ i, Test i)
    (hf : Efficient F P) :
    negligible (fun i ↦ ENNReal.ofReal
      |score (sample i (plain i)) (F i) - score ($ᵗ Sample i) (F i)|) := by
  apply offset_secure hl P 1 F hf
  exact Eventually.of_forall fun i ↦ ⟨Unit,inferInstance,by simp,fun _ ↦ (),fun _ ↦ blank i,rfl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeNoisy

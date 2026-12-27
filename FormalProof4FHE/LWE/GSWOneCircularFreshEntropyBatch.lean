import FormalProof4FHE.LWE.GSWOneCircularFreshEntropyProjection

/-! # Conditional collision probability and a separate offset for each label -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FreshEntropy
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RowColumn (rate change branch compressed)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (sum_expect abs_mean)

/-! ## Replacing one response at a time in a translated batch -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "testLaw" => NativeHints.translated k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "RingK" => ZMod (modulus k)

local notation "Col" => Fin (count k)
local notation "M" => count k
local notation "W" => width k

local notation "Weights" => Bits (dimension k) → ℝ

theorem uniform (D : offer) :
    score idealView D = 𝔼 A : Mask, 𝔼 y : Y, test k D (A,y) := by
  have he : score idealView D = 𝔼 X, test k D X := by
    simp only [score,GSWOneCircular.ideal,PairBalance.test,map_eq_bind_pure_comp,
      Function.comp_def,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
      SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [he,← Finset.univ_product_univ,Finset.expect_product]

theorem averaged (D : offer) (s : Ks) (z : Obs) :
    (𝔼 v : Y, score (testLaw s (z + (0,v))) D) = score idealView D := by
  simp_rw [PairBalance.eval]
  rw [uniform,Finset.expect_comm]
  refine Fintype.expect_equiv (Equiv.addRight z.1) _ _ fun A ↦ ?_
  rw [← PairBalance.commute]
  conv_rhs =>
    rw [← expectation_const (ProbComp.sampleIID M (fresh k)) (𝔼 y, test k D (_,y))]
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  refine Fintype.expect_equiv (Equiv.addLeft (binaryEmbed s ᵥ* A + e + z.2)) _ _ fun v ↦ ?_
  simp only [Equiv.coe_addLeft,Equiv.coe_addRight]
  apply congrArg (test k D)
  apply Prod.ext <;> simp [add_assoc]

def before (a : ℕ) (v : Y) : Y := fun c ↦ if c.val < a then v c else 0

noncomputable def atStep (D : offer) (z : Obs) (s : Ks) (a : ℕ) :=
  𝔼 v : Y, score (testLaw s (z + (0,before k a v))) D

theorem begin_eq (D : offer) (z : Obs) (s : Ks) :
    atStep k D z s 0 = score (testLaw s z) D := by
  have he (v : Y) : before k 0 v = 0 := by funext c; simp [before]
  simp only [atStep,he,show (0,0) = (0:Obs) from rfl,add_zero,Finset.expect_const Finset.univ_nonempty]

theorem end_eq (D : offer) (z : Obs) (s : Ks) :
    atStep k D z s M = score idealView D := by
  have he (v : Y) : before k M v = v := by funext c; simp [before]
  simp only [atStep,he,averaged]

theorem insert (c : Col) (v : Y) (u : RingK) :
    before k (c.val+1) (v + Pi.single c u) =
      before k c.val v + Pi.single c (v c + u) := by
  funext j
  by_cases he : j = c
  · subst j
    simp [before]
  have hj : j.val ≠ c.val := he ∘ Fin.ext
  simp only [before,Pi.add_apply,Pi.single_eq_of_ne he,add_zero,
    show j.val < c.val+1 ↔ j.val < c.val by omega]

theorem next (D : offer) (z : Obs) (s : Ks) (c : Col) :
    atStep k D z s (c.val+1) =
      𝔼 v, avg k 0 (rate k D c s (z + (0,before k c.val v))) 0 := by
  have ht (u : RingK) : atStep k D z s (c.val+1) =
      𝔼 v, rate k D c s (z + (0,before k c.val v)) (v c + u) := by
    symm
    refine Fintype.expect_equiv (Equiv.addRight (Pi.single c u : Y)) _ _ fun v ↦ ?_
    simp only [RowColumn.rate,Equiv.coe_addRight,insert,add_assoc,Prod.mk_add_mk,add_zero]
  rw [← Finset.expect_const (s := (Finset.univ : Finset RingK)) Finset.univ_nonempty
    (atStep k D z s (c.val+1))]
  refine (Finset.expect_congr rfl fun u _ ↦ ht u).trans ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun v _ ↦ ?_
  simp only [avg,pow_zero,one_mul,zero_add]
  exact Fintype.expect_equiv (Equiv.addLeft (v c)) _ _ fun _ ↦ rfl

noncomputable def loss (k : ℕ) := (count k:ℝ) * width k * 2

theorem column (d : ℕ) (D : offer) (z : Obs) (c : Col) {ε : ℝ}
    (hc : SourceRank.Close k d D ε) (μ : Weights) (hμ : ∀ s, 0 ≤ μ s) :
    (∑ s, μ s * |atStep k D z s c.val - atStep k D z s (c.val+1)|) ≤
      W * (charge k d μ ε + charge k d μ ε) := by
  let F (v : Y) (s : Ks) := rate k D c s (z + (0,before k c.val v))
  have he (s : Ks) :
      atStep k D z s c.val - atStep k D z s (c.val+1) =
        𝔼 v, ∑ j ∈ Finset.Ico 0 W, layer k j (F v s) 0 := by
    rw [next]
    simp_rw [← DigitSlice.telescope k (F _ s) 0 (Nat.zero_le W)]
    rw [Finset.expect_sub_distrib]
    simp only [F,atStep,RowColumn.rate,Pi.single_zero,show (0,0) = (0:Obs) from rfl,add_zero]
  simp_rw [he]
  refine mean hμ (fun s v ↦ ∑ j ∈ Finset.Ico 0 W, layer k j (F v s) 0) ?_
  intro v
  have ht := total hμ (Finset.Ico 0 W) (fun s j ↦ layer k j (F v s) 0)
    (fun j _ ↦ digit k d D c j (z + (0,before k c.val v)) hc μ hμ)
  rw [Nat.card_Ico,Nat.sub_zero] at ht
  exact ht

theorem finite (d : ℕ) (D : offer) (z : Obs) {ε : ℝ}
    (hc : SourceRank.Close k d D ε) (μ : Weights) (hμ : ∀ s, 0 ≤ μ s) :
    (∑ s, μ s * |score (testLaw s z) D - score idealView D|) ≤
      loss k * ((∑ s, μ s) * ε + root k d μ) := by
  let a := W * (charge k d μ ε + charge k d μ ε)
  have ht : ∀ j ≤ M, (∑ s, μ s * |atStep k D z s 0 - atStep k D z s j|) ≤ (j:ℝ) * a := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      have hg := ih (Nat.le_of_succ_le hj)
      have hs := column k d D z ⟨j,hj⟩ hc μ hμ
      refine le_trans ?_ (add_le_add hg hs)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub_le _ (atStep k D z s j) _) (hμ s)
  have hs := ht M le_rfl
  simp only [begin_eq,end_eq] at hs
  refine hs.trans (le_of_eq ?_)
  unfold a charge loss
  ring

end

/-! ## A separate polynomial observer and offset for every label -/

section

variable {J : Type} [Fintype J]

theorem sum_root (a c b : J → ℝ) (C : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (hc : 0 ≤ C) (hs : (∑ i, a i) = 1)
    (he : ∀ i, c i ≤ a i * b i) :
    (∑ i, Real.sqrt (c i * C)) ≤ Real.sqrt ((∑ i, b i) * C) := by
  have ht (i : J) : Real.sqrt (c i * C) ≤ Real.sqrt (a i) * Real.sqrt (b i * C) := by
    rw [← Real.sqrt_mul (ha i),← mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (he i) hc)
  refine (Finset.sum_le_sum (fun i _ ↦ ht i)).trans ?_
  apply Real.le_sqrt_of_sq_le
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp only [Real.sq_sqrt (ha _),Real.sq_sqrt (mul_nonneg (hb _) hc),hs,
    one_mul,Finset.sum_mul,le_refl]

end

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Half" => (1/2:ℝ)^k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "testLaw" => NativeHints.translated k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

local notation "Weights" => Bits (dimension k) → ℝ

variable {J : Type} [Fintype J]

/-- A probability mass on the side information and the binary secret.
A per-label bound on its collision probability suffices. -/
structure Source (μ : J → Weights) (b : J → ℝ) : Prop where
  nonneg : ∀ i s, 0 ≤ μ i s
  normalized : (∑ i, ∑ s, μ i s) = 1
  positive : ∀ i, 0 ≤ b i
  collision : ∀ i, (∑ s, μ i s ^ 2) ≤ (∑ s, μ i s) * b i

theorem of_cap (μ : J → Weights) (b : J → ℝ) (hμ : ∀ i s, 0 ≤ μ i s)
    (hs : (∑ i, ∑ s, μ i s) = 1) (hb : ∀ i s, μ i s ≤ b i) : Source k μ b where
  nonneg := hμ
  normalized := hs
  positive i := (hμ i (fun _ ↦ false)).trans (hb i _)
  collision i := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hb i s) (hμ i s)

noncomputable def error (μ : J → Weights) (D : J → offer) (z : J → Obs) :=
  ∑ i, ∑ s, μ i s * |score (testLaw s (z i)) (D i) - score idealView (D i)|

theorem bound (d : ℕ) (D : J → offer) (z : J → Obs) {ε : ℝ}
    (hc : ∀ i, SourceRank.Close k d (D i) ε)
    (μ : J → Weights) (b : J → ℝ) (hs : Source k μ b) :
    error k μ D z ≤ loss k * (ε + Real.sqrt ((∑ i, b i) * (((N+1)^d:ℕ):ℝ))) := by
  refine (Finset.sum_le_sum (fun i _ ↦ finite k d (D i) (z i) (hc i) (μ i) (hs.nonneg i))).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,hs.normalized,one_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by unfold loss; positivity)
  unfold root
  exact sum_root (fun i ↦ ∑ s, μ i s) (fun i ↦ ∑ s, μ i s ^ 2) b (((N+1)^d:ℕ):ℝ)
    (fun i ↦ Finset.sum_nonneg fun s _ ↦ hs.nonneg i s) hs.positive (by positivity)
    hs.normalized hs.collision

def reserve (d : ℕ) := Nat.clog 2 (N+1) * d + 2*k

theorem pay (d : ℕ) (b : J → ℝ) (hb : (∑ i, b i) ≤ (1/2:ℝ)^reserve k d) :
    Real.sqrt ((∑ i, b i) * (((N+1)^d:ℕ):ℝ)) ≤ Half := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,(mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_⟩
  have he : (N+1)^d ≤ 2^(Nat.clog 2 (N+1)*d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr he) (by positivity)).trans ?_
  rw [reserve,Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_right_comm,
    ← mul_pow,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_pow,one_mul,
    ← pow_mul,Nat.mul_comm k 2]

end

end FormalProof4FHE.LWE.GSWOneCircular.FreshEntropy

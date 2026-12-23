import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMeanCharge

/-! # Uniform bounds on all translated tests at the smaller index -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)
local notation "thin" => ProbComp.sampleIID (count l) (narrow l)


open Tangent (gate)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
local notation "doubleBatch" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Input dimension l
local notation "halves" => splitEquiv R n (count l) (count l)


open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem envelope (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧ ∀ i,
      0 ≤ δ i ∧ Bound (atRoot i) (addCost.eval i+J.eval i) (δ i) := by
  let C := addCost+J
  let P := (C+C+1).comp (Polynomial.X^2)
  choose G hg hm using maximum dimension P
  refine ⟨_,index_negligible (hl P G hg),?_⟩
  intro i
  constructor
  · rw [cost,advantage_eq_boolDistAdvantage]
    exact abs_nonneg _
  intro t ht
  apply hm _ t
  apply ht.budget
  unfold P
  rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
  have h := poly_mono (C+C+1) (show i ≤ atRoot i ^ 2 by have := square_bound i; omega)
  simpa only [C,Polynomial.eval_add,Polynomial.eval_one] using h

theorem budget (hl : Hard dimension) (A J : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∃ δ : ℝ, Bound (atRoot i) (addCost.eval i+J.eval i) δ ∧
      ∀ p : ℝ, 1 ≤ ((A.eval i:ℕ):ℝ)*p →
        ((A.eval i:ℕ):ℝ)*(3*δ) + fee ρ (atRoot i) ≤ p*quota (atRoot i)/2 := by
  obtain ⟨δ,hd,hb⟩ := envelope hl J
  let g := fun i : ℕ ↦ ((A.eval i:ℕ):ℝ)*(3*δ i) + fee ρ (atRoot i)
  have hg : negligible (fun i ↦ ENNReal.ofReal (g i)) := by
    apply negligible_ofReal_add _ (index_negligible (small_fee ρ))
    apply scaled A
    simpa only [Polynomial.eval_ofNat,Nat.cast_ofNat] using scaled 3 hd
  have hn (i) : 0 ≤ g i := by
    have := (hb i).1
    unfold g fee Reduction.loss
    positivity
  filter_upwards [within (scaled (2*A) hg) (fun i ↦ mul_nonneg (Nat.cast_nonneg _) (hn i))]
    with i hi
  refine ⟨_,(hb i).2,?_⟩
  intro p hp
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at hi
  have hs : 0 < p := by
    by_contra! he
    linarith only [hp,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (A.eval i)) he]
  change g i ≤ _
  linarith only [mul_le_mul_of_nonneg_left hi hs.le,mul_le_mul_of_nonneg_right hp (hn i)]

end Mini.Remix.Roll.Wet.Public

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

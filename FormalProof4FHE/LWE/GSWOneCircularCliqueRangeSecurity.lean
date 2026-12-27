import FormalProof4FHE.LWE.GSWOneCircularCliqueRangeBand

/-! # Extrapolating the mean score to the original key -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CliqueRange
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
open FreshEntropy (Source of_cap advice reserve error)
open NativeHints (Label as_message restore)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank toZero zero_bound)
open PrecisionGates (twoWidths twoWidths_fits)
open NativeShort (dist dif mem_dif)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
open FreshSphere (order bits flip flip_eq spare)
open FreshSphere renaming radius → halfSize
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Products LinearPart product gadgetBlock signal_product at_level at_public)
open SparseClique (supports shift profile leaf changeGap few tokens)

/-! ## Interpolating the average score at even support sizes -/

section

def depth (k : ℕ) := (k+1)^2/7

theorem fits (k : ℕ) : 8*(halfSize k * depth k ^ 2) ≤ dimension k := by
  have h₀ : 7*depth k ≤ (k+1)^2 := Nat.mul_div_le _ _
  have h₁ := Nat.mul_le_mul_left (k+1) (Nat.pow_le_pow_left h₀ 2)
  rw [size_eq,halfSize]
  nlinarith only [h₁,show 0 ≤ (k+1)*depth k^2 from Nat.zero_le _]

theorem large (k : ℕ) (hk : 2 ≤ k) : 1 ≤ depth k := by
  have hx : 3^2 ≤ (k+1)^2 := Nat.pow_le_pow_left (by omega) _
  unfold depth
  omega

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Signs" => Finset (Fin (dimension k)) → Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "adv" => advantage (native k) N (publicSamples k) (fresh k)
local notation "Bags" => supports (dimension k)
local notation "H" => FreshSphere.radius k

noncomputable def table (D : offer) (a : Signs) : Rows → ℝ :=
  fun U ↦ leaf k D 0 U (a U)

noncomputable def curve (D : offer) (a : Signs) : ℕ → ℝ :=
  Interaction.mean (table k D a)

theorem curve_eq (D : offer) (a : Signs) (j : ℕ) :
    curve k D a j = 𝔼 U ∈ Bags j, table k D a U := by
  rw [curve,Interaction.mean,Finset.expect_eq_sum_div_card,SparseClique.size]
  rfl

theorem original (D : offer) (a : Signs) :
    |curve k D a 0| = adv D := by
  rw [curve_eq,← SparseClique.anchor]
  have hx : SparseClique.shift k (a ∅) ∅ = 0 := by
    rw [SparseClique.shift]
    suffices SparseClique.cross k (SparseClique.direction (modulus k) (a ∅) ∅) = 0 by
      rw [this,Matrix.mulVec_zero]
    funext p
    rcases p with ⟨i,j⟩
    cases j using Fin.cases <;> simp [SparseClique.cross,SparseClique.direction]
  simp [supports,table,leaf,hx]

theorem later (D : offer) (a : Signs) (j : ℕ) :
    |curve k D a (2*j)| ≤ changeGap k j D 0 (fun _ ↦ a) := by
  rw [curve_eq]
  exact (Finset.abs_expect_le _ _).trans (SparseClique.branches k j D 0 a)

theorem interpolate (D : offer) (a : Signs) (P : Polynomial ℝ) (hp : P.natDegree < depth k)
    {δ ε : ℝ} (ha : ∀ j ≤ (H * depth k^2), |curve k D a (2*j) - P.eval (j : ℝ)| ≤ δ)
    (hb : ∀ j, H ≤ j → 8*j ≤ N → changeGap k j D 0 (fun _ ↦ a) ≤ ε) :
    adv D ≤ δ + (2*depth k:ℝ) * (δ + ε) := by
  rw [← original k D a]
  have hz := ha 0 (Nat.zero_le _)
  rw [mul_zero,Nat.cast_zero] at hz
  refine (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub (curve k D a 0) (P.eval 0))).trans ?_
  refine add_le_add hz (Extrapolate.origin_bound H P hp _ ?_)
  intro j hj hl
  refine (sub_le_iff_le_add.mp
    (abs_sub_abs_le_abs_sub (P.eval (j : ℝ)) (curve k D a (2*j)))).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    exact ha _ hl
  exact (later k D a j).trans (hb j hj ((Nat.mul_le_mul_left _ hl).trans (fits k)))

end

end

/-! ## Security from polynomial approximation in the support size -/

section

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem tiny {δ ε : ℕ → ℝ}
    (hd : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (δ i + (2*depth i:ℝ) * (δ i + ε i))) := by
  refine negligible_ofReal_add hd (negligible_of_le ?_
    (scaled ((Polynomial.X+1)^2) (negligible_ofReal_add hd he)))
  intro i
  rw [ENNReal.ofReal_mul (by positivity)]
  conv_rhs => rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  exact_mod_cast (show 2*depth i ≤ (i+1)^2 by unfold depth; omega)

theorem secure (hl : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (a : ∀ i, Finset (Fin (dimension i)) → Bits (dimension i))
    {δ : ℕ → ℝ} (hd : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (ha : ∀ᶠ i in atTop, ∃ T : Polynomial ℝ, T.natDegree < depth i ∧
      ∀ j ≤ (halfSize i * depth i^2), |curve i (D i) (a i) (2*j) - T.eval (j : ℝ)| ≤ δ i) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,he,h⟩ := gap hl P
  refine negligible_of_eventuallyLE ?_ (tiny hd he)
  filter_upwards [h,ha] with i hi ht
  obtain ⟨T,hp,hq⟩ := ht
  exact ENNReal.ofReal_le_ofReal (interpolate i _ _ T hp hq
    (fun j hj hn ↦ hi _ (hD i) j hj hn _ _))

theorem exact_degree (hl : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (a : ∀ i, Finset (Fin (dimension i)) → Bits (dimension i))
    (ha : ∀ᶠ i in atTop, ∃ T : Polynomial ℝ, T.natDegree < depth i ∧
      ∀ j ≤ (halfSize i * depth i^2), curve i (D i) (a i) (2*j) = T.eval (j : ℝ)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  refine secure hl P D hD a DiscreteGaussianTail.half_pow_negligible ?_
  filter_upwards [ha] with i hi
  obtain ⟨T,hp,hq⟩ := hi
  refine ⟨T,hp,fun j hj ↦ ?_⟩
  rw [hq _ hj,sub_self,abs_zero]
  positivity

end

end FormalProof4FHE.LWE.GSWOneCircular.CliqueRange

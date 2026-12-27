import FormalProof4FHE.LWE.GSWOneCircularLocalAverageMean

/-! # Approximating local tables in mean absolute error -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LocalAverage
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
open Pivotal (mass Active initial earlier origin budget)
open Pivotal (shifted)
open NativeSparse (Random Tree)
open RowColumn (rate change Flat)
open NativeHints (Label restore)

open DigitSlice (maskAt draw)
open RowColumn (branch compressed)
open BitPlane (table)

open DigitPanel (entry board)
open PanelBlock (prior outside mix cut allowance marked)
open RowChoices (charge charge_nn)

open PairRows (order)
open LocalPanels (reserve free matrix)
open NativeHints (expose)
open PanelBlock (internal)

open DigitPanel (randomize)
open LocalPanels (displaced)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (abs_mean)

section

variable {n : ℕ}
local notation "Bs" => Bits n
local notation "Sg" s:arg x:arg => (Parity.walsh s x : ℝ)

theorem part (U : Finset (Fin n)) (s : Bs) (f : Bs → ℝ) :
    |probe s f| ≤ 𝔼 w, |probe (cut U s) (fun x ↦ f (mix U x w))| := by
  unfold NativeDiagonal.probe
  rw [PanelBlock.average U]
  refine (Finset.abs_expect_le _ _).trans ?_
  refine Finset.expect_le_expect fun w _ ↦ ?_
  have he (x : Bs) : Sg s (mix U x w) * f (mix U x w) =
      Sg (cut U s) x * f (mix U x w) * Sg s (mix U (fun _ ↦ false) w) := by
    rw [PanelBlock.signs,mul_right_comm]
  simp only [he,← Finset.expect_mul]
  rcases Parity.unit s (mix U (fun _ ↦ false) w) with h|h <;> simp [h]

theorem compare (s : Bs) (f g : Bs → ℝ) :
    |probe s f| - |probe s g| ≤ 𝔼 x, |f x - g x| := by
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← NativeDiagonal.probe_linear,NativeDiagonal.probe]
  refine (Finset.abs_expect_le _ _).trans ?_
  refine Finset.expect_le_expect fun x _ ↦ ?_
  rw [abs_mul,NativeDiagonal.signs]
  split <;> simp

end

section

variable (k : ℕ)

variable (U : Finset (Fin (dimension k)))
local notation "Tables" => HelperEntropy.Observation k → NativeHints.Label k U →
  (Fin (dimension k) → ZMod (modulus k)) → Bits (dimension k) →
  Bits (dimension k) → Bits (dimension k) → ℝ

noncomputable def error (d : ℕ) (F G : Tables) :=
  localMean k U d (fun X a u w t ↦ 𝔼 x, |F X a u w t x - G X a u w t x|)

theorem approximate (d : ℕ) {F G : Tables} {δ : ℝ}
    (hg : ∀ X a u w, energy (G X a u w) ≤ (2:ℝ)^free k d U)
    (he : error k U d F G ≤ δ) : Fits k U d F δ := by
  refine ⟨fun X a u w t ↦ |probe t (G X a u w t)|,?_,?_⟩
  · intro X a u w
    simp only [sq_abs]
    exact hg X a u w
  exact le_trans (local_le k U d fun _ _ _ _ _ ↦ compare _ _ _) he

theorem by_rank (d : ℕ) {F G : Tables} {δ : ℝ}
    (hb : ∀ X a u w s x, |G X a u w s x| ≤ 1)
    (hg : ∀ X a u w, (Matrix.of (G X a u w)).rank ≤ 2^free k d U)
    (he : error k U d F G ≤ δ) : Fits k U d F δ := by
  refine approximate k U d (fun X a u w ↦ (NativeDiagonal.energy_rank _
    (hb X a u w)).trans ?_) he
  exact_mod_cast hg X a u w

theorem interactive (d : ℕ) {F G : Tables} {δ : ℝ}
    (hg : ∀ X a u w, Random 1 (free k d U) (G X a u w))
    (he : error k U d F G ≤ δ) : Fits k U d F δ :=
  approximate k U d (fun X a u w ↦ NativeDiagonal.random_energy (hg X a u w)) he

theorem exact_fit (d : ℕ) {F : Tables} {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : ∀ X a u w, energy (F X a u w) ≤ (2:ℝ)^free k d U) :
    Fits k U d F δ := by
  refine approximate k U d hg ?_
  exact local_uniform k U d fun _ _ _ _ _ ↦ by simpa

end

end FormalProof4FHE.LWE.GSWOneCircular.LocalAverage

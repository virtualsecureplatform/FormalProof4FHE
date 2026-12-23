import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFloodUnion

/-! # Building the table from average-case noisy trials -/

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
namespace Mini.Remix.Roll.Wet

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


theorem nonnegative (l : ℕ) : 0 ≤ price ρ l := by
  unfold price mixPrice fee Reduction.loss
  positivity

def localTrials (h : Room) (J : Polynomial ℕ) (a : ℕ) :=
  ∀ j, live k l j → ∃ (f : Trial k l) (p : ℝ), Cheap k f (J.eval k) ∧
    0 ≤ p ∧ p ≤ 1 ∧ 1 ≤ (a:ℝ)*p ∧ (𝔼 s, charge k ρ h j f p s) ≤ p*quota l

theorem table (hk : 1 ≤ k) (h : Room) (A J : Polynomial ℕ)
    (ht : localTrials k ρ h J (A.eval k))
    (hc : ((A.eval k : ℕ):ℝ)*price ρ l ≤ quota l)
    (hd : (1/2:ℝ)^k ≤ quota l) :
    ∃ F : Batch l → System k, computes k F ((gates A (addCost+J)).eval k) ∧
      1 ≤ success k h F (tolerance k) +
        (Fintype.card {j : Edge k // live k l j}:ℝ)*(3*quota l) := by
  have rows (j : Edge k) : ∃ F : TrialRow, Fast k F (A.eval k*k*(stepCost (addCost+J)).eval k) ∧
      (live k l j → error k h j F ≤ 3*quota l) := by
    by_cases hj : live k l j
    · obtain ⟨f,p,hf,hp,hu,ha,hb⟩ := ht j hj
      have hm : 0 ≤ price ρ l := nonnegative ρ l
      have hz : price ρ l ≤ p*quota l := by
        linarith only [mul_le_mul_of_nonneg_right ha hm,mul_le_mul_of_nonneg_left hc hp]
      obtain ⟨F,hF,hr⟩ := amplify k ρ h j f J hf hp hu
        (show 0 ≤ 2*quota l by unfold quota; positivity) (by linarith) _ ha
      exact ⟨F,hF,fun _ ↦ by linarith⟩
    exact ⟨_,zero_fast k _,fun he ↦ (hj he).elim⟩
  choose G hg hr using rows
  refine ⟨fun X j ↦ G j X,?_,simultaneous k h _ hr⟩
  apply (assemble k (fun X j ↦ G j X) (fun j _ ↦ hg j)).budget
  have he : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective
  simp only [gates,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,
    Polynomial.eval_one,size_eq,Disclosure.Selective.Counts.high_width k hk,scale]
  gcongr

end Mini.Remix.Roll.Wet

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

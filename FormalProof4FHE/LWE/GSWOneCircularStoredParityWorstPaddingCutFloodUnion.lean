import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFloodIterate

/-! # Joint success with the original narrow errors -/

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


local notation "Active" => {j : Edge k // live k l j}

theorem simultaneous (h : Room) (F : Batch l → System k) {b : ℝ}
    (hr : ∀ j, live k l j → error k h j (fun X ↦ F X j) ≤ b) :
    1 ≤ success k h F (tolerance k) + (Fintype.card Active:ℝ)*b := by
  let miss := fun (x : Secret l × Batch l) (j : Active) ↦
    flag (bad k h j.val (fun X ↦ F X j.val) x.1 x.2)
  have hs : expectation draw (fun x ↦ ∑ j, miss x j) ≤ (Fintype.card Active:ℝ)*b := by
    simp only [expectation,Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using!
      Finset.sum_le_sum (s := Finset.univ) (fun (j : Active) _ ↦ hr j.val j.property)
  refine le_trans ?_ (add_le_add le_rfl hs)
  rw [success,← expectation_add]
  conv_lhs => rw [← expectation_const draw (1:ℝ)]
  apply Span.mono_E
  intro x
  have hn (j : Active) (_ : j ∈ Finset.univ) : 0 ≤ miss x j := by
    unfold miss flag
    split <;> norm_num
  split
  · exact le_add_of_nonneg_right (Finset.sum_nonneg hn)
  next hf =>
    unfold covers at hf
    push Not at hf
    obtain ⟨j,hj,hb⟩ := hf
    have he : bad k h j (fun X ↦ F X j) x.1 x.2 := not_le.mpr hb
    rw [zero_add]
    have hl := Finset.single_le_sum hn (Finset.mem_univ (⟨j,hj⟩ : Active))
    simpa only [miss,flag,ite_eq_left he] using hl

end Mini.Remix.Roll.Wet

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

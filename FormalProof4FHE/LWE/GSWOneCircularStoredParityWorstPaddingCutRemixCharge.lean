import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRemixHash

/-! # Choosing one tape and one set of unused columns before the challenge -/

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
namespace Mini.Remix

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (publicSamples k)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Wide" => BatchTranscript R n r₀


def initialMasks (h : Room) (C : Tbl) (c : Tape) (A : Pad l) :=
  masks k h C (Recycle.rows (Recycle.mix (Recycle.rows.symm A) c))

noncomputable def bad (h : Room) (C : Tbl) (c : Tape) (g : ShortSolver k) (t : ℕ)
    (X : Batch l) := if succeeds k g t (initialMasks k h C c X.1) then (0:ℝ) else 1

theorem choose_inputs (h : Room) (g : ShortSolver k) (t : ℕ) :
    ∃ (C : Tbl) (c : Tape), expectation draw (fun x ↦ bad k h C c g t x.2) ≤
      shortRisk k g t + slackCost k l := by
  let F := fun A ↦ if succeeds k g t A then (0:ℝ) else 1
  obtain ⟨C,_,hc⟩ := Finset.exists_min_image Finset.univ
    (fun C ↦ 𝔼 A, F (masks k h C A)) Finset.univ_nonempty
  have hm := (Finset.le_expect Finset.univ_nonempty hc).trans (combine_uniform k h F).le
  obtain ⟨c,hu⟩ := choose_mix k (l := l) (fun A ↦ succeeds k g t (masks k h C A))
  refine ⟨C,c,?_⟩
  simp only [Pair.instanceDraw,Span.bind_E,expectation_pure,bad]
  have ht (A : Pad l) := expectation_const (ProbComp.sampleIID (count l) (narrow l))
    (if succeeds k g t (initialMasks k h C c A) then (0:ℝ) else 1)
  simp_rw [ht]
  rw [expectation_const,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact hu.trans (add_le_add hm le_rfl)

end Mini.Remix

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

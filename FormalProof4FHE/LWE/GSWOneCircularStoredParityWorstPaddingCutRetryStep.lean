import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRetryHash

/-! # One deterministic retry on the same samples -/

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
namespace Mini.Remix.Roll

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


theorem fail_replace (h : Room) (j : Edge k) (f : Trial k l) (F : TrialRow)
    (s : Secret l) (A : Pad l) (c : Tape) :
    fails k h j (replace k f F c) s A → lossEvent k h j f F s A (mixed A c) := by
  rintro ⟨e,he,hb⟩
  have hm : Recycle.recycle (observation s A e) c =
      observation s (mixed A c) (Recycle.mix e c) :=
    Recycle.encode_mix (binaryEmbed s) (Recycle.rows.symm A) e c
  unfold replace at hb
  rw [hm] at hb
  have he' := Recycle.mix_bound e _ he c
  unfold lossEvent
  split
  · refine ⟨_,he',?_⟩
    rintro ⟨ha,hy⟩
    rw [ite_eq_left ha] at hb
    exact hb hy
  next hn =>
    split at hb
    · exact ⟨_,he',by assumption,hb⟩
    exact (hn ⟨_,he,hb⟩).elim

theorem retry_step (h : Room) (j : Edge k) (f : Trial k l) (F : TrialRow)
    (p : ℝ) : ∃ c : Tape, risk k h j (replace k f F c) ≤
      (1-p)*risk k h j F + (𝔼 s, penalty k h j f p s) + mixPrice l := by
  obtain ⟨c,_,hc⟩ := Finset.exists_min_image Finset.univ
    (fun c : Tape ↦ risk k h j (replace k f F c)) Finset.univ_nonempty
  refine ⟨c,(Finset.le_expect Finset.univ_nonempty hc).trans ?_⟩
  unfold risk
  rw [Finset.expect_comm,Finset.mul_expect,← Finset.expect_add_distrib,
    ← Finset.expect_const (s := Finset.univ) (ι := Secret l) Finset.univ_nonempty (mixPrice l),
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [Finset.expect_comm]
  refine le_trans ?_ ((hashed (lossEvent k h j f F s)).trans ?_)
  · apply Finset.expect_le_expect
    intro A _
    apply Finset.expect_le_expect
    intro d _
    by_cases ht : fails k h j (replace k f F d) s A
    · simp [flag,ht,fail_replace k h j f F s A d ht]
    simp only [flag,ite_eq_right ht]
    split <;> norm_num
  apply add_le_add_left
  have hi := Finset.expect_le_expect (s := Finset.univ) (fun A _ ↦ ideal_step k h j f F p s A)
  simpa only [Finset.expect_add_distrib,← Finset.mul_expect,
    Finset.expect_const Finset.univ_nonempty] using hi

end Mini.Remix.Roll

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

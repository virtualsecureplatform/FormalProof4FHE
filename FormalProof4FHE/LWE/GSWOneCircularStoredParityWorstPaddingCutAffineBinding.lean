import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAffineCount

/-! # The low transcript binds even a candidate selected using the high rows -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

theorem low_false_rate (b : ℕ) (hb : (2*b+1)*2 ≤ u) (s t : Secret k)
    (hne : s ≠ t) (e : Edge k → ℤ) :
    (𝔼 A : PairMasks, flag (lowFits k b t (carryView k A s e).1)) ≤ 1/2^E₀ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let H : (Edge k → ZMod u) → (PairMasks) :=
    fun z ↦ (fun j ↦ Pi.single i (if s i then z j else -z j),0)
  let F : (PairMasks) → ℝ := fun A ↦ flag (lowFits k b t (carryView k A s e).1)
  have he (z : Edge k → ZMod u) : (𝔼 A, F (A+H z)) = 𝔼 A, F A :=
    Fintype.expect_equiv (Equiv.addRight (H z)) _ F (fun _ ↦ rfl)
  have ha (A : PairMasks) : (𝔼 z, F (A+H z)) ≤ 1/2^E₀ := by
    let Y := (carryView k A s e).1
    refine le_trans ?_ (low_false_count k b hb
      (fun j ↦ (Y j).2 - dotProduct (binaryEmbed t) (Y j).1))
    apply Finset.expect_le_expect
    intro z _
    have ht (j : Edge k) := low_false_shift k A s t i hi e j z
    simp only [F,flag,lowFits,H,ht,Y,le_refl]
  have ht := Finset.expect_le Finset.univ_nonempty (fun A _ ↦ ha A)
  rw [Finset.expect_comm] at ht
  simpa only [he,Finset.expect_const Finset.univ_nonempty] using ht

set_option maxHeartbeats 500000 in
theorem low_binding (hk : 3 ≤ k) (b : ℕ) (hb : (2*b+1)*2 ≤ u)
    (s : Secret k) (e : Edge k → ℤ) (f : (PairMasks) → Secret k) :
    (𝔼 A : PairMasks, flag (lowFits k b (f A) (carryView k A s e).1)) ≤
      (𝔼 A, flag (f A = s)) + 2/(2:ℝ)^N := by
  let F (t : Secret k) (A : PairMasks) :=
    flag (s ≠ t ∧ lowFits k b t (carryView k A s e).1)
  have hf (t : Secret k) : (𝔼 A, F t A) ≤ 1/2^E₀ := by
    by_cases h : s = t
    · apply Finset.expect_le Finset.univ_nonempty
      intro A _
      rw [show F t A = 0 from ite_eq_right (fun hc ↦ hc.1 h)]
      positivity
    refine le_trans (Finset.expect_le_expect ?_) (low_false_rate k b hb s t h e)
    intro A _
    simp only [F,flag,ne_eq,h,not_false_eq_true,true_and,le_refl]
  have hs : (𝔼 A, ∑ t, F t A) ≤ 2/(2:ℝ)^N := by
    rw [Finset.expect_sum_comm]
    refine le_trans (b := ∑ _t : Secret k, (1:ℝ)/2^E₀) (Finset.sum_le_sum (fun t _ ↦ hf t)) ?_
    have hh : packCost k ≤ 2/(2:ℝ)^N := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (packed_small k hk).trans (by norm_num)
    simpa [Secret,packCost] using hh
  refine le_trans ?_ (add_le_add le_rfl hs)
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  have hn (t : Secret k) (_ : t ∈ Finset.univ) : 0 ≤ F t A := by
    unfold F flag
    split <;> norm_num
  refine le_trans ?_ (add_le_add le_rfl (Finset.single_le_sum hn (Finset.mem_univ (f A))))
  by_cases h : f A = s
  · simp [flag,F,h]; split <;> norm_num
  simp [F,flag,h,Ne.symm h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

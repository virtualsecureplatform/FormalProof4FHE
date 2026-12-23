import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRoundMask

/-! # Transfer of the mistake probability to exact rounded labels -/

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
namespace Mini.Remix.Roll.Wet.Public.Rounded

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


local notation "r" => radius l
local notation "B" => (radius l * radius l)
local notation "U" => ZMod (radius l * radius l)
attribute [local instance] base


def readsLabels (f : Trial k l) :=
  ∀ (A : Pad l) (b c : Err), (∀ i, label (b i) = label (c i)) →
    f.accept (A,b) = f.accept (A,c) ∧ f.answer (A,b) = f.answer (A,c)

noncomputable def exactRisk (h : Room) (j : Edge k) (f : Trial k l) :=
  𝔼 s, 𝔼 A : Pad l, flag (loss k h j f s False (A,binaryEmbed s ᵥ* A))

noncomputable def roundingCost (l : ℕ) := (count l:ℝ) * (3*(1/2:ℝ)^l)

theorem comparison (hl : 1 ≤ l) (h : Room) (j : Edge k) (f : Trial k l)
    (hf : readsLabels k f) :
    mistake k smallFlood h j f ≤ exactRisk k h j f + roundingCost l := by
  unfold mistake exactRisk
  rw [← Finset.expect_const (ι := Secret l) Finset.univ_nonempty (roundingCost l),
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  let near := fun (A : Pad l) i ↦ flag (boundary ((binaryEmbed s ᵥ* A) i))
  have hh : (𝔼 A, ∑ i, near A i) ≤ roundingCost l := by
    rw [Finset.expect_sum_comm]
    simpa only [roundingCost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      using! Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ column hl s i)
  refine le_trans ?_ (add_le_add le_rfl hh)
  rw [rate,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  let E := ProbComp.sampleIID (count l) (smallFlood.sample l)
  conv_rhs => rw [← expectation_const E (_ + _)]
  apply supported
  intro e he
  have hn (i) (_ : i ∈ Finset.univ) : 0 ≤ near A i := by
    unfold near flag
    split <;> norm_num
  by_cases hx : ∃ i, boundary ((binaryEmbed s ᵥ* A) i)
  · obtain ⟨i,hi⟩ := hx
    have hu : 1 ≤ ∑ i, near A i := by
      simpa only [near,flag,ite_eq_left hi] using Finset.single_le_sum hn (Finset.mem_univ i)
    refine le_trans (b := (1:ℝ)) ?_ (hu.trans (le_add_of_nonneg_left ?_))
    all_goals unfold flag; split <;> norm_num
  have ht (i) : (mag (e i)).natAbs ≤ r :=
    UniformInterval.sample_support_centered_bound _ _ _ _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he i)
  obtain ⟨ha,hb⟩ := hf A (binaryEmbed s ᵥ* A + e) (binaryEmbed s ᵥ* A)
    (fun i ↦ stable hl _ _ (ht i) (fun hi ↦ hx ⟨i,hi⟩))
  simp only [loss,bad,observation,ha,hb]
  exact le_add_of_nonneg_right (Finset.sum_nonneg hn)

end Mini.Remix.Roll.Wet.Public.Rounded

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

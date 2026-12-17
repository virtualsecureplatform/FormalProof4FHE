import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeBudget

/-! # Finding two accepted weights on a short progression -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope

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


def point (t : ℕ) (a : T) (i : ℕ) := a + ((stepWeight k t*i : ℕ):T)

def hit (t m : ℕ) (P : T → Prop) (a : T) :=
  ∃ i j : Fin m, i < j ∧ P (point k t a i.val) ∧ P (point k t a j.val)

theorem shifted (P : T → Prop) (t i : ℕ) :
    (𝔼 a, flag (P (point k t a i))) = 𝔼 a, flag (P a) :=
  Fintype.expect_equiv (Equiv.addRight ((stepWeight k t*i : ℕ):T)) _ _ (fun _ ↦ rfl)

theorem hit_bound (P : T → Prop) (t m : ℕ) :
    (m:ℝ)*(𝔼 a, flag (P a)) ≤ 1+(m:ℝ)*(𝔼 a, flag (hit k t m P a)) := by
  have ht (a : T) : (∑ i : Fin m, flag (P (point k t a i.val))) ≤
      1+(m:ℝ)*flag (hit k t m P a) := by
    let S := Finset.univ.filter (fun i : Fin m ↦ P (point k t a i.val))
    have he : (∑ i : Fin m, flag (P (point k t a i.val))) = (S.card:ℝ) := by
      unfold S
      rw [← Finset.sum_boole]
      rfl
    rw [he]
    by_cases hh : hit k t m P a
    · have hc : S.card ≤ m := by simpa using Finset.card_le_univ S
      rw [flag,ite_eq_left hh,mul_one]
      exact (show (S.card:ℝ) ≤ m by exact_mod_cast hc).trans (by linarith)
    rw [flag,ite_eq_right hh,mul_zero,add_zero]
    norm_cast
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hx := (Finset.mem_filter.mp hi).2
    have hy := (Finset.mem_filter.mp hj).2
    exact le_antisymm (le_of_not_gt (fun h ↦ hh ⟨j,i,h,hy,hx⟩))
      (le_of_not_gt (fun h ↦ hh ⟨i,j,h,hx,hy⟩))
  have hh := Finset.expect_le_expect (s := Finset.univ) (fun a _ ↦ ht a)
  rw [Finset.expect_sum_comm] at hh
  simpa only [shifted,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,← Finset.mul_expect] using hh

end Mini.Remix.Roll.Wet.Public.Slope

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

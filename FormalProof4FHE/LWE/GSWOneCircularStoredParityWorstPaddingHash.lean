import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingSplit

/-! # Fixing a single subset-sum tape for a predicate on all masks -/

open OracleComp Matrix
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
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

variable (P : (Fin m → Pad k) × Pad k → Prop)

noncomputable def charge (X : Recycle.Table vec (needed k m)) : ℝ :=
  if P (splitMasks k m X) then 0 else 1

theorem hash_average :
    (𝔼 c : Taps k m, 𝔼 A : src, charge k P (Recycle.mix A c)) ≤
      (𝔼 U : Fin m → Pad k, 𝔼 D : Pad k, if P (U,D) then (0:ℝ) else 1) + price k m := by
  let K := fun (_ : src) (X : Recycle.Table vec (needed k m)) ↦
    (pure (decide (¬P (splitMasks k m X))) : ProbComp Bool)
  have h := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (Recycle.hash K)
  have hq (A : src) (X : Recycle.Table vec (needed k m)) :
      Pr[= true | K A X].toReal = charge k P X := by
    by_cases hx : P (splitMasks k m X) <;> simp [K,charge,hx]
  rw [PartialSearch.event,PartialSearch.event] at h
  simp only [PartialSearch.event,hq,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,Finset.expect_const Finset.univ_nonempty] at h
  have he : (𝔼 X, charge k P X) =
      𝔼 U : Fin m → Pad k, 𝔼 D : Pad k, if P (U,D) then (0:ℝ) else 1 := by
    have ht := Fintype.expect_equiv (splitMasks k m) (charge k P)
      (fun z ↦ if P z then (0:ℝ) else 1) (fun _ ↦ rfl)
    rw [ht,← Finset.univ_product_univ,Finset.expect_product]
  rw [Finset.expect_comm,← he]
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans h)

theorem choose_taps :
    ∃ c : Taps k m, (𝔼 A : src, charge k P (Recycle.mix A c)) ≤
      (𝔼 U : Fin m → Pad k, 𝔼 D : Pad k, if P (U,D) then (0:ℝ) else 1) + price k m := by
  obtain ⟨c,_,hc⟩ := Finset.exists_min_image Finset.univ
    (fun c : Taps k m ↦ 𝔼 A : src, charge k P (Recycle.mix A c)) Finset.univ_nonempty
  exact ⟨c,(Finset.le_expect Finset.univ_nonempty hc).trans (hash_average k P)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountSeparate

/-! # Separate bounds on visible mask entries and incident controls -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open IntervalCover.Circuit.Gates (samples)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
open scoped Classical


theorem combined_bound {U : Type} [Fintype U] {r u : ℕ} (hu : Fintype.card U ≤ 2^u)
    (hr : r + k ≤ N) (ht : charge k + u + k ≤ N) :
    combined k r (Fintype.card (Record k × U)) ≤
      (((samples+1).eval k : ℕ) : ℝ) * (1/2:ℝ)^k := by
  let h := max r (charge k + u)
  have hh : h + k ≤ N := by unfold h; omega
  rw [combined,Fintype.card_prod,Polynomial.eval_add,Polynomial.eval_one,Nat.cast_add]
  refine le_trans ?_ (ratio k (b := 1) hh)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply add_le_add
  · exact Nat.cast_le.mpr (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
  apply Nat.cast_le.mpr
  rw [one_mul]
  refine (Nat.mul_le_mul (record_card k) hu).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (le_max_right _ _)

variable (S : ∀ j, Finset (Fin (dimension j))) (r : ℕ → ℕ) (W : ∀ j, Plan j (r j))
    (B : Polynomial ℕ) (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    (hr : ∀ᶠ j in Filter.atTop, r j + j ≤ dimension j)
    (hs : ∀ᶠ j in Filter.atTop, charge j + (S j).card + j ≤ dimension j)

include hf hr hs in
theorem plan_secure (hl : Hard size)
    (hw : ∀ j, usesPlan j (incident j (S j)) (F j) (W j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (transfer hl B (fun j ↦ incident j (S j)) F hf (fun j ↦ incidentSlope j (S j)))
    (scaled (samples+1) DiscreteGaussianTail.half_pow_negligible))
  filter_upwards [hr,hs] with j hj ht
  apply ENNReal.ofReal_le_ofReal
  refine (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl ?_)
  refine (separate_bound j _ (F j) (W j) (incident_affine j (S j)).choose
    (fun u ↦ (Affine.genuine j).1 + u.val.1) (fun u ↦ u.val.2)
    (incident_affine j (S j)).choose_spec (hw j)).trans ?_
  apply combined_bound j _ hj ht
  rw [Fintype.card_coe]
  exact Affine.Digits.BinaryControls.card j (S j)

variable {m : ℕ} (idx : Fin (count k) → Fin m → Fin (dimension k))

def coordinates : Plan k m := fun j l ↦ Pi.single (idx j l) 1

def readsEntries : Prop :=
  ∀ (A B' : Table k) (y : Body k), (∀ j, I j = true → ∀ i, A i j = B' i j) →
    (∀ j l, A (idx j l) j = B' (idx j l) j) → f (save (A,y)) = f (save (B',y))

theorem entry_plan (h : readsEntries k I f idx) : usesPlan k I f (coordinates k idx) := by
  intro Y hy hz A y
  apply h
  · intro j hj i
    simp [hz j hj i]
  intro j l
  have hh : Y (idx j l) j = 0 := by simpa [coordinates] using hy j l
  simp [hh]

include hf hr in
theorem entries_secure (hl : Hard size)
    (ht : ∀ᶠ j in Filter.atTop, scale j ^ 4 + (S j).card ≤ dimension j)
    (J : ∀ j, Fin (count j) → Fin (r j) → Fin (dimension j))
    (hw : ∀ j, readsEntries j (incident j (S j)) (F j) (J j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  refine plan_secure S r (fun j ↦ coordinates j (J j)) B F hf hr ?_ hl
    (fun j ↦ entry_plan j _ _ _ (hw j))
  filter_upwards [ht,Filter.eventually_ge_atTop 31] with j hj hj'
  have := charge_bound j hj'
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts

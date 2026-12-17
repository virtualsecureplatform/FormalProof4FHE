import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountAverage
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountBits

/-! # Recovery from high digits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k

variable (B : Batch k)


local notation "read" => unpack (native k) (publicSamples k)

def topWires : Signals (View k) :=
  {g | ∃ j : Index N M (width k), L ≤ j.2.2.val ∧ (fun v ↦ bit j (read v)) = g}

theorem include_top : Builds (Circuit.wires k) (topWires k) 0 := by
  apply Builds.wires
  rintro _ ⟨j,_,rfl⟩
  exact ⟨_,⟨j,rfl⟩,rfl⟩

theorem plug_wires :
    Builds (topWires k) (pull (plugView k B) (Circuit.wires k)) 0 := by
  have he : pull (plugView k B) (Circuit.wires k) = Set.range
      (fun j : Index N M (width k) ↦ fun v ↦ bit j (read (plugView k B v))) := by
    unfold Circuit.wires stored pull batch unpack
    rw [Set.image_image,← Set.range_comp]
    rfl
  rw [he]
  have hb (j : Index N M (width k)) :
      Builds (topWires k) {fun v ↦ bit j (read (plugView k B v))} 0 := by
    rcases j with ⟨_|l,c,d⟩
    · simp only [plugView,unpack,readView_storeTranscript,bit,replug,splice_word]
      by_cases h : d.val < L
      · simp only [ite_eq_left h]
        exact .constant _ _
      simp only [ite_eq_right h]
      exact single ⟨(none,c,d),le_of_not_gt h,rfl⟩
    simp only [plugView,unpack,readView_storeTranscript,bit,replug,Matrix.of_apply,splice_word]
    by_cases h : d.val < L
    · simp only [ite_eq_left h]
      exact .constant _ _
    simp only [ite_eq_right h]
    exact single ⟨(some l,c,d),le_of_not_gt h,rfl⟩
  simpa only [mul_zero] using! bank _ hb

def TopFits (b : ℕ) := ∀ i, Builds (topWires k) {fun v ↦ f v i} b

theorem plug_fits {b : ℕ} (hf : Fits k f b) : TopFits k (f ∘ plugView k B) b := by
  intro i
  have h := (hf i).subst (plugView k B)
  unfold pull at h
  rw [Set.image_singleton] at h
  exact ((plug_wires k B).series h).budget (by omega)

def HighHard : Prop :=
  ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, TopFits j (F j) (P.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j)))

theorem high_iff : OneWay ↔ HighHard := by
  constructor
  · intro h P F hf
    exact h P F fun j i ↦ ((include_top j).series (hf j i)).budget (by omega)
  intro h P F hf
  choose A ha using fun j ↦ fix_low j (F j)
  have hb := h P (fun j ↦ F j ∘ plugView j (A j)) fun j ↦ plug_fits j _ _ (hf j)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (ha j))
    (negligible_ofReal_add hb penalty_small)

theorem circular_iff_high (hl : Hard dimension) : Circular ↔ HighHard :=
  (circular_iff_oneWay hl).trans high_iff

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts

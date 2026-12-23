import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftOrbit

/-! # How much verified recovery survives randomizing the hidden pivots? -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

variable {d l : ℕ} (e : Fin d ⊕ Fin l ≃ Fin (dimension k))
  (hg : 0 < (native k).levels)
local notation "Z" => Orbit.Pivots (modulus k) d
local notation "replace" => Orbit.complete e (native k) (publicSamples k) hg

def propose (f : Guess k) : Solver k :=
  fun _ v ↦ pure (candidate k v (f v))

def patched (v : View k) (z : Z) : View k := save (replace (raw k v) z)

noncomputable def passes (f : Guess k) (v : View k) (z : Z) : ℝ :=
  if accepts k (raw k v) (f (patched k e hg v z)) then 1 else 0

noncomputable def fraction (f : Guess k) (v : View k) :=
  expectation ($ᵗ Z) (passes k e hg f v)

theorem fixed_prefix (v : View k) (z : Z) (t : Secret k) :
    accepts k (raw k (patched k e hg v z)) t ↔ accepts k (raw k v) t := by
  have h : ((replace (raw k v) z).2 - binaryEmbed t ᵥ* (replace (raw k v) z).1) ∘ index k =
      ((raw k v).2 - binaryEmbed t ᵥ* (raw k v).1) ∘ index k := by
    funext j
    simp only [Function.comp_apply,Pi.sub_apply,public_fixed]
    rfl
  unfold accepts
  have hr : raw k (patched k e hg v z) = replace (raw k v) z := by
    simp only [raw,patched,readView_storeTranscript]
  rw [hr,h]

theorem score_eq (f : Guess k) :
    success k e hg (propose k f) = expectation K (fraction k e hg f) := by
  unfold success randomized
  rw [PartialSearch.event]
  apply congrArg (expectation _)
  funext v
  unfold Orbit.randomize
  rw [PartialSearch.event]
  apply congrArg (expectation _)
  funext z
  change Pr[= true | observe k (check k (propose k f)) (patched k e hg v z)].toReal = _
  rw [observe,PartialSearch.event]
  rw [← expectation_const ($ᵗ HSeed k) (passes k e hg f v z)]
  apply congrArg (expectation _)
  funext H
  simp [check,propose,solves_iff,fixed_prefix,passes]
  split <;> simp

theorem fraction_nonneg (f : Guess k) (v : View k) : 0 ≤ fraction k e hg f v := by
  unfold fraction expectation
  apply Finset.sum_nonneg
  intro z _
  apply mul_nonneg ENNReal.toReal_nonneg
  unfold passes
  split <;> norm_num

noncomputable def residual (f : Guess k) (m : ℕ) :=
  expectation K fun v ↦
    if accepts k (raw k v) (f v) ∧ (m:ℝ) * fraction k e hg f v < 1 then (1:ℝ) else 0

theorem sandwich (f : Guess k) (m : ℕ) :
    residual k e hg f m ≤ Rows.score k f ∧
    Rows.score k f ≤ residual k e hg f m + m * success k e hg (propose k f) := by
  rw [residual,Rows.score,score_eq,← expectation_const_mul,← expectation_add]
  constructor
  · apply Span.mono_E
    intro v
    unfold raw
    split_ifs <;> grind
  apply Span.mono_E
  intro v
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (fraction_nonneg k e hg f v)
  unfold raw
  split_ifs <;> grind

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full

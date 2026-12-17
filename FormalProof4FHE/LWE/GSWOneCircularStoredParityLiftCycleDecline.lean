import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCyclePrecision

/-! # One-sided stability solely for whole-secret verification -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

def StableVerification (O : ∀ j, ViewObserver j) : Prop :=
  ∀ P : Polynomial ℕ, negligible (fun j ↦ ENNReal.ofReal
    (decline j (O j) ((horizon P).eval j)))

theorem stable_of_pseudo (hp : Pseudorandom) (B : Polynomial ℕ) (O : ∀ j, ViewObserver j)
    (ho : Small O B) : StableVerification O := by
  intro P
  let F := fun j (z : Edges j) ↦ |test j (O j) z|
  choose a _ ha using fun j ↦ Finset.exists_max_image Finset.univ (F j) Finset.univ_nonempty
  have ht := (pseudo_iff.mp hp) _ _ (translated_size ho a)
  refine negligible_of_le ?_ (negligible_ofReal_add ht ht)
  intro j
  apply ENNReal.ofReal_le_ofReal
  dsimp only
  rw [← test_zero,test_alter,add_zero]
  exact (le_abs_self _).trans (decline_bound j _ (ε := F j (a j))
    (fun z ↦ ha j z (Finset.mem_univ _)) _)

theorem signed_gap (hl : Hard dimension) (B : Polynomial ℕ) (O : ∀ j, ViewObserver j)
    (ho : Small O B) (hs : StableVerification O) :
    negligible (fun j ↦ ENNReal.ofReal (Leakage.gap j
      (StoredParity.signal (native j) (publicSamples j)) (readout j (O j)))) := by
  obtain ⟨ε,he,hu⟩ := simultaneous hl B
  refine precision (f := fun j ↦ decline j (O j)) hs (scaled (size+1) he) ?_
  intro j hj t L hL ht
  rw [Polynomial.eval_add,Polynomial.eval_one,size_eq]
  exact positive_gap j _ hj t L hL ht (hu j _ (ho j))

def CheckStability : Prop :=
  ∀ (B : Polynomial ℕ) (f : ∀ j, Guess j),
    (∀ j i, Builds (wires j) {fun v ↦ f j v i} (B.eval j)) →
    StableVerification (verifier (fun j v ↦ pure (f j v)))

theorem circular_iff_decline (hl : Hard dimension) : Circular ↔ CheckStability := by
  rw [circular_iff_oneWay hl]
  constructor
  · intro hw B f hf
    exact stable_of_pseudo (pseudorandom_of_oneWay hw) _ _ (verification B f hf)
  intro hs B f hf
  let S : ∀ j, Candidate j := fun j x ↦ pure (f j x)
  have hv := signed_gap hl _ (verifier S) (verification B f hf) (hs B f hf)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hv
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 2] with j hj
  apply ENNReal.ofReal_le_ofReal
  refine (StoredParity.real_le (fresh j) (native j) (publicSamples j) (wideRadius j) (S j)
    (fresh_bound j)).trans ?_
  refine le_trans ?_ (add_le_add le_rfl ((StoredParity.false_positive (native j) (publicSamples j)
    (wideRadius j) (S j)).trans (margin j hj)))
  rw [key_law]
  unfold Sketch.accept
  exact (sub_add_cancel _ _).symm.le

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle

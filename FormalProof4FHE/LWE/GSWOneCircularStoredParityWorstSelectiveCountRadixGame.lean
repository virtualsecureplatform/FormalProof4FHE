import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixWires

/-! # Reducing the modulus of the full fresh batch -/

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


local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

local notation "φ" => GSWBinaryRandomization.signal gshape gwt (binaryEmbed s)
local notation "A₀" => Matrix (Fin N) (Fin M) S
local notation "b₀" => Fin M → S

local notation "I" => Option (Fin N)
local notation "E" => ProbComp.sampleIID M (fresh k)

local notation "SmallBatch" => BatchTranscript S N M

local notation "w" => (width k - L)
local notation "read" => unpack (native k) (publicSamples k)

abbrev RadixGuess (j : ℕ) :=
  BatchTranscript (ZMod (radixSize j)) (dimension j) (count j) → Secret j

variable (g : RadixGuess k)

def SmallFits (b : ℕ) := ∀ i, Builds (batch D N M w) {fun X ↦ g X i} b

noncomputable def smallWins :=
  expectation ($ᵗ Secret k) fun a ↦ expectation (smallKey k a) fun X ↦
    @ite ℝ (g X = a) (Classical.propDecidable _) 1 0


theorem small_read_fits {b : ℕ} (hg : SmallFits k g b) : Fits k (g ∘ readSmall k) b := by
  intro i
  have h := (hg i).subst (readSmall k)
  unfold pull at h
  rw [Set.image_singleton] at h
  exact ((read_small_wires k).series h).budget (by omega)

theorem small_store_fits {b : ℕ} (hf : TopFits k f b) : SmallFits k (f ∘ storeSmall k) b := by
  intro i
  have h := (hf i).subst (storeSmall k)
  unfold pull at h
  rw [Set.image_singleton] at h
  exact ((store_small_wires k).series h).budget (by omega)

theorem small_read_distance :
    |wins k (g ∘ readSmall k) - smallWins k g| ≤ penalty k := by
  simp only [wins_joint,Fragile.freshJoint,Span.bind_E,expectation_pure,Function.comp_apply,
    readSmall,unpack,readView_storeTranscript,smallWins]
  refine (abs_average _ _ _).trans ?_
  conv_rhs => rw [← expectation_const ($ᵗ Secret k) (penalty k)]
  apply Span.mono_E
  intro a
  have he (p : Prop) (d : Decidable p) :
      @ite ℝ p d 1 0 = @ite ℝ p (Classical.propDecidable _) 1 0 := by
    rw [Subsingleton.elim d (Classical.propDecidable p)]
  refine le_trans (le_of_eq ?_) (small_distance k a (fun X ↦ g X = a))
  apply congrArg abs
  apply congrArg (· - _)
  apply congrArg (expectation _)
  funext X
  exact he _ _

theorem small_store_distance {b : ℕ} (hf : TopFits k f b) :
    |wins k f - smallWins k (f ∘ storeSmall k)| ≤ penalty k := by
  have h := small_read_distance k (f ∘ storeSmall k)
  simp only [wins_joint,Function.comp_apply,readSmall,unpack,readView_storeTranscript,
    top_roundtrip k f hf] at h
  rw [wins_joint]
  exact h

def RadixHard : Prop :=
  ∀ (P : Polynomial ℕ) (G : ∀ j, RadixGuess j), (∀ j, SmallFits j (G j) (P.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (smallWins j (G j)))

theorem radix_iff : OneWay ↔ RadixHard := by
  constructor
  · intro h P G hg
    have hn := h P (fun j ↦ G j ∘ readSmall j) fun j ↦ small_read_fits j _ (hg j)
    refine negligible_of_le ?_ (negligible_ofReal_add hn penalty_small)
    intro j
    exact ENNReal.ofReal_le_ofReal
      (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (small_read_distance j (G j))).2)
  intro h
  apply high_iff.mpr
  intro P F hf
  have hn := h P (fun j ↦ F j ∘ storeSmall j) fun j ↦ small_store_fits j _ (hf j)
  refine negligible_of_le ?_ (negligible_ofReal_add hn penalty_small)
  intro j
  exact ENNReal.ofReal_le_ofReal
    (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (small_store_distance j (F j) (hf j))).1)

theorem circular_iff_radix (hl : Hard dimension) : Circular ↔ RadixHard :=
  (circular_iff_oneWay hl).trans radix_iff

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts

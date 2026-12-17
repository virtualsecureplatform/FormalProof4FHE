import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRedacted
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstDualHardness

/-! # Uniform SIS with the visible key as auxiliary information -/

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


open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows (index)
open Correction.Affine.Rigidity.Public.Rows.Projection (HSeed Columns Lift.Image Lift.project pack)
local notation "J" => Option (Fin N) × Fin M
local notation "U" => ZMod W
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash
local notation "Yspace" => Lift.Image k



open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

abbrev SideSolver (j : ℕ) := Secret j → Observation j → Columns j → Solution j

variable (T : SideSolver k)

def solved (C : Columns k) (v : Observation k) := Solves k C (T s v C)

noncomputable def assisted :=
  expectation ($ᵗ Secret k) fun t ↦ linked k t (solved k t T)

theorem fixed_side (hk : 3 ≤ k) :
    ∃ t v, assisted k T ≤
      successOn k (fun C ↦ pure (T t v C)) ($ᵗ Columns k) + separation k := by
  let r := fun p : Secret k × Observation k ↦
    successOn k (fun C ↦ pure (T p.1 p.2 C)) ($ᵗ Columns k)
  obtain ⟨⟨t,v⟩,_,ha⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  refine ⟨t,v,?_⟩
  change assisted k T ≤ r (t,v) + separation k
  rw [assisted,← expectation_const ($ᵗ Secret k) (r (t,v) + separation k)]
  apply Span.mono_E
  intro a
  have h := (le_abs_self _).trans (separation_bound k a (solved k a T) hk)
  refine (sub_le_iff_le_add'.mp h).trans (add_le_add ?_ le_rfl)
  rw [separate,swap ($ᵗ Columns k),← expectation_const (key a) (r (t,v))]
  apply Span.mono_E
  intro X
  refine le_trans (le_of_eq ?_) (ha (a,visible k X) (Finset.mem_univ _))
  unfold r successOn
  rw [PartialSearch.event]
  apply congrArg (expectation _)
  funext C
  simp only [checkSolution,map_pure,← RandomCheck.indicator,expectation_pure,decide_eq_true_eq,solved]
  split_ifs <;> simp [*]


def SideFits (b : ℕ) := ∀ t v i,
  Has (matrixWires k) (width k) (fun C ↦ T t v C i) b

theorem assisted_secure (hs : UniformSIS) (P : Polynomial ℕ) (F : ∀ j, SideSolver j)
    (hf : ∀ j, SideFits j (F j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (assisted j (F j))) := by
  have h (j : ℕ) : ∃ t v, 3 ≤ j → assisted j (F j) ≤
      successOn j (fun C ↦ pure (F j t v C)) ($ᵗ Columns j) + separation j := by
    by_cases hj : 3 ≤ j
    · obtain ⟨t,v,ht⟩ := fixed_side j (F j) hj
      exact ⟨t,v,fun _ ↦ ht⟩
    exact ⟨fun _ ↦ false,0,fun hh ↦ (hj hh).elim⟩
  choose t v ht using h
  let S : SolverFamily := fun j C ↦ pure (F j (t j) (v j) C)
  have hm : MatrixCircuit S :=
    ⟨P,fun j ↦ F j (t j) (v j),fun _ ↦ rfl,fun j ↦ hf j (t j) (v j)⟩
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (hs S hm) separation_small)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  exact ENNReal.ofReal_le_ofReal (ht j hj)

theorem assisted_binary (hl : Hard depth) (P : Polynomial ℕ) (F : ∀ j, SideSolver j)
    (hf : ∀ j, SideFits j (F j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (assisted j (F j))) :=
  assisted_secure (uniformSIS_of_binary hl) P F hf

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts

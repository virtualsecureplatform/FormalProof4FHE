import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftLocal

/-! # Preserving the SIS matrix and every vertex sum in the same comparison -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice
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

def update (z : Piv) (v : View k) : View k := save (raw k v + (0,expand k z))

theorem same_matrix (z : Piv) (v : View k) (H : HSeed k) :
    matrix k H (update k z v) = matrix k H v := by
  have he := Full.unchanged k E (Orbit.levels k) H (raw k v)
    (Orbit.extract E (native k) (publicSamples k) (Orbit.levels k) (raw k v).2 + z)
  rw [Orbit.translation] at he
  refine he.trans ?_
  simp only [matrix,readView_storeTranscript,raw]

theorem same_degrees (z : Balanced k) (x : Piv) :
    degrees k (x + z.val) = degrees k x := by
  rw [map_add,AddMonoidHom.mem_ker.mp z.property,add_zero]

noncomputable def joint (D : Test k) :=
  𝔼 z : Balanced k, Sketch.accept (K >>= fun v ↦ do
    let H ← $ᵗ HSeed k
    D (matrix k H v) (update k z.val v))

theorem score_joint (D : Test k) :
    joint k D - Sketch.accept (U >>= observe k D) = score k (observe k D) := by
  unfold joint score
  rw [← Finset.expect_const (s := Finset.univ (α := Balanced k)) Finset.univ_nonempty
    (Sketch.accept (U >>= observe k D)),← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro z _
  rw [← test,test_eq]
  unfold alter moved observe
  have hh (v : View k) (H : HSeed k) :
      matrix k H (save (unpack (native k) (publicSamples k) v + (0,expand k z.val))) =
        matrix k H v := same_matrix k _ v H
  simp only [hh]
  rfl

theorem transfer (S : Solver k) :
    joint k (Full.check k S) ≤ |score k (observe k (Full.check k S))| + Full.loss k +
      successOn k (Full.solve k S) ($ᵗ Columns k) := by
  have he := Full.uniform k (Full.check k S)
  unfold successOn
  rw [Full.check_eq,← score_joint]
  unfold ProbComp.boolDistAdvantage at he
  unfold Sketch.accept
  linarith [le_abs_self (joint k (Full.check k S) -
    Pr[= true | U >>= observe k (Full.check k S)].toReal),abs_le.mp he]

theorem dual (S : Solver k) (hk : 8 * Dual.limit k < modulus k) :
    joint k (Full.check k S) ≤ |score k (observe k (Full.check k S))| + Full.loss k +
      2 * LearningWithErrors.realAdvantage (Dual.problem k) (Dual.test k (Full.solve k S)) :=
  (transfer k S).trans (add_le_add le_rfl (Dual.finite k _ hk))

theorem joint_secure (hl : Hard dimension) (B : Polynomial ℕ)
    (S : ∀ j, Solver j)
    (hs : Small (fun j ↦ observe j (Full.check j (S j))) B)
    (hu : negligible (fun j ↦ ENNReal.ofReal (successOn j (Full.solve j (S j)) ($ᵗ Columns j)))) :
    negligible (fun j ↦ ENNReal.ofReal (joint j (Full.check j (S j)))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add (secure hl B _ hs) DiscreteGaussianTail.half_pow_negligible) hu)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  apply ENNReal.ofReal_le_ofReal
  exact (transfer j _).trans (add_le_add (add_le_add le_rfl
    (Projection.exponential j _ (entropy j hj).2)) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice

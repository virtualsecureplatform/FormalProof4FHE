import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleSecurity
import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftBalancedSIS

/-! # Projected SIS success with the genuine view and with neutral shifts -/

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


noncomputable def joint (D : Test k) :=
  𝔼 z : Piv, Sketch.accept (K >>= fun v ↦ do
    let H ← $ᵗ HSeed k
    D (matrix k H v) (update k (project k z) v))

theorem score_joint (D : Test k) :
    joint k D - Sketch.accept (U >>= observe k D) = score k (observe k D) := by
  unfold joint score
  rw [← Finset.expect_const (s := Finset.univ (α := Piv)) Finset.univ_nonempty
    (Sketch.accept (U >>= observe k D)),← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro z _
  rw [test_eq]
  unfold alter moved observe
  have hh (v : View k) (H : HSeed k) :
      matrix k H (save (unpack (native k) (publicSamples k) v + (0,expand k (project k z)))) =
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

/-- The only extra term for the genuine input tests the hidden random cycle. -/
theorem genuine (hk : 7 ≤ k) (S : Solver k) {ε : ℝ}
    (h : ∀ z, stepGap k (alter k z (observe k (Full.check k S))) ≤ ε) :
    Sketch.accept (K >>= observe k (Full.check k S)) ≤
      (let b := ((N*N:ℕ):ℝ) * (ε+ε)
       ((N*N:ℕ):ℝ) * (b+b+b)) +
      (|score k (observe k (Full.check k S))| + Full.loss k +
        successOn k (Full.solve k S) ($ᵗ Columns k)) := by
  have he := finite_bound k hk _ h
  rw [key_law,← score_joint,sub_sub_sub_cancel_right] at he
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans he)).trans
    (add_le_add le_rfl (transfer k S))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle

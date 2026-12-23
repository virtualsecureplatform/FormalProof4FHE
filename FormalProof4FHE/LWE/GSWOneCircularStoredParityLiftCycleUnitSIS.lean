import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleUnitGame
import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleSIS

/-! # A unit-cycle condition for the genuine SIS verification experiment -/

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


theorem unit_joint (D : Test k) :
    unitGap k (observe k D) = |(𝔼 p : I × I, Sketch.accept (K >>= fun v ↦ do
        let H ← $ᵗ HSeed k
        D (matrix k H v) (update k (direction k p) v))) -
      Sketch.accept (K >>= observe k D)| := by
  rw [unit_game]
  have hh (p : I × I) (v : View k) (H : HSeed k) :
      matrix k H (save (unpack (native k) (publicSamples k) v + (0,expand k (direction k p)))) =
        matrix k H v := same_matrix k _ v H
  unfold alter moved observe
  simp only [hh]
  rfl

noncomputable def verified (S : Solver k) :=
  Sketch.accept (K >>= observe k (Full.check k S))

theorem verified_le (S : Solver k) :
    verified k S ≤ |Leakage.gap k Q (readout k (observe k (Full.check k S)))| + Full.loss k +
      successOn k (Full.solve k S) ($ᵗ Columns k) := by
  have he := Full.uniform k (Full.check k S)
  unfold successOn verified
  rw [Full.check_eq,key_law]
  unfold ProbComp.boolDistAdvantage at he
  unfold Sketch.accept
  linarith [le_abs_self (Pr[= true | K >>= observe k (Full.check k S)].toReal -
    Pr[= true | U >>= observe k (Full.check k S)].toReal),abs_le.mp he]

theorem verified_secure (hl : Hard dimension) (B : Polynomial ℕ)
    (S : ∀ j, Solver j)
    (hs : Small (fun j ↦ observe j (Full.check j (S j))) B)
    (hr : Robust (fun j ↦ observe j (Full.check j (S j))))
    (hu : negligible (fun j ↦ ENNReal.ofReal (successOn j (Full.solve j (S j)) ($ᵗ Columns j)))) :
    negligible (fun j ↦ ENNReal.ofReal (verified j (S j))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add (gap_of_unit hl B _ hs hr) DiscreteGaussianTail.half_pow_negligible) hu)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  apply ENNReal.ofReal_le_ofReal
  exact (verified_le j _).trans (add_le_add (add_le_add le_rfl
    (Projection.exponential j _ (entropy j hj).2)) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle

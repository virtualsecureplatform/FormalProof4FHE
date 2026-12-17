import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleWalk

/-! # A hidden random four-cycle through the fixed edge -/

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


local instance dim_ne (j : ℕ) : NeZero (dimension j) := ⟨by
  simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]⟩

/-- Draw two indices with replacement. Invalid choices leave the sample alone. -/
noncomputable def direction (p : I × I) : Piv :=
  if hk : 7 ≤ k then
    if Distinct k (anchors k hk) p.1 p.2 then square k (anchors k hk) p.1 p.2 else 0
  else 0

noncomputable def move (p : I × I) : R →+ Piv where
  toFun c := c • direction k p
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _

noncomputable def stepGap (D : ViewObserver k) :=
  |walk (move k) (test k D) 0 - test k D 0|

theorem game (D : ViewObserver k) :
    stepGap k D = |(𝔼 p : I × I, 𝔼 c : R, Sketch.accept (K >>= alter k (move k p c) D)) -
      Sketch.accept (K >>= D)| := by
  rw [stepGap,walk,test_zero,key_law]
  simp only [zero_add,test_eq,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty,sub_sub_sub_cancel_right]

theorem test_alter (D : ViewObserver k) (z w : Piv) :
    test k (alter k z D) w = test k D (z+w) := by
  rw [test,test,alter,read_moved,Leakage.gap,Leakage.gap]
  apply congrArg (expectation _)
  funext s
  rw [translated_center]
  simp [centered,phase,adjusted,add_comm,add_left_comm]

theorem step_alter (D : ViewObserver k) (z : Piv) :
    stepGap k (alter k z D) = |walk (move k) (test k D) z - test k D z| := by
  simp only [stepGap,walk,test_alter,zero_add,add_zero]

theorem finite_bound (hk : 7 ≤ k) (D : ViewObserver k) {ε : ℝ}
    (h : ∀ z, stepGap k (alter k z D) ≤ ε) :
    |Leakage.gap k Q (readout k D) - score k D| ≤
      let b := ((N*N:ℕ):ℝ) * (ε+ε)
      ((N*N:ℕ):ℝ) * (b+b+b) := by
  have hu (z) : |walk (move k) (test k D) z - test k D z| ≤ ε := by
    rw [← step_alter]; exact h z
  apply comparison k hk D (ε := ((N*N:ℕ):ℝ) * (ε+ε))
  intro z w hw
  rcases hw with rfl | ⟨i,j,c,hij,rfl⟩
  · have hn : 0 ≤ ε := (abs_nonneg _).trans (h 0)
    rw [add_zero,sub_self,abs_zero]
    positivity
  have hb := max_shift (move k) (test k D) hu (i,j) c z
  have hm : move k (i,j) c = c • square k (anchors k hk) i j := by
    change c • direction k (i,j) = _
    simp [direction,hk,hij]
  rw [hm,Fintype.card_prod,Fintype.card_fin] at hb
  exact hb

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle

import FormalProof4FHE.LWE.GSWOneCircularTriangleZeroShuffle

/-! # Directly comparing real and zero scores on a common short table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CoupledVote
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleCenter (yes)
open BinaryGuessCheck (signedChoice)

theorem formula (P Q : ProbComp Bool) :
    yes (signedChoice P Q) = (yes P + 1 - yes Q)/2 :=
  BinaryGuessCheck.probOutput_true_signedChoice P Q

theorem average {X : Type} [Fintype X] (μ : ProbComp X) (A B : X → ProbComp Bool)
    (P Q : ProbComp Bool) {ε : ℝ}
    (ha : (expectation μ fun x ↦ |yes (A x) - yes P|) ≤ ε)
    (hb : (expectation μ fun x ↦ |yes (B x) - yes Q|) ≤ ε) :
    (expectation μ fun x ↦ |yes (signedChoice (A x) (B x)) - yes (signedChoice P Q)|) ≤ ε := by
  have hp (x : X) :
      |yes (signedChoice (A x) (B x)) - yes (signedChoice P Q)| +
      |yes (signedChoice (A x) (B x)) - yes (signedChoice P Q)| ≤
      |yes (A x) - yes P| + |yes (B x) - yes Q| := by
    rw [formula,formula,← two_mul]
    have he := abs_sub (yes (A x) - yes P) (yes (B x) - yes Q)
    convert he using 1
    conv_lhs => lhs; rw [← abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [← abs_mul]
    congr 1
    ring
  have h := Span.mono_E μ hp
  rw [expectation_add,expectation_add] at h
  linarith

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "test" => IntervalTriangle.Table k → ProbComp Bool
local notation "adv" => GSWOneCircular.advantage (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "zeroView" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "Tr" => IntervalTriangle.Table k
local notation "cost" => IntervalTriangle.cost k

/-- This one-table reader selects a branch with a fair coin. -/
def paired (F : offer) : test := fun X ↦
  signedChoice (TriangleShuffle.reader k F X) (TriangleZero.reader k F X)

def actual (F : offer) := signedChoice (honest >>= F) (zeroView >>= F)

def reference (F : offer) := signedChoice (fair >>= F) (fair >>= F)

noncomputable def gap (F : offer) := |yes (actual k F) - yes (reference k F)|

theorem double (P Q R : ProbComp Bool) :
    let a := |yes (signedChoice P Q) - yes (signedChoice R R)|
    a + a = |yes P - yes Q| := by
  dsimp only
  rw [formula,formula,← two_mul]
  conv_lhs => lhs; rw [← abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [← abs_mul]
  congr 1
  ring

theorem identity (F : offer) : gap k F + gap k F = adv F :=
  double (honest >>= F) (zeroView >>= F) (fair >>= F)

theorem source (he : B ≤ v) (F : offer) :
    (expectation (IntervalTriangle.source k) fun X ↦ |yes (paired k F X) - yes (actual k F)|) ≤ cost :=
  average _ (TriangleShuffle.reader k F) (TriangleZero.reader k F) (honest >>= F) (zeroView >>= F)
    (TriangleShuffle.source k he F) (TriangleZero.source k F)

theorem ideal (F : offer) :
    (expectation ($ᵗ Tr) fun X ↦ |yes (paired k F X) - yes (reference k F)|) ≤ cost :=
  average _ (TriangleShuffle.reader k F) (TriangleZero.reader k F) (fair >>= F) (fair >>= F)
    (TriangleShuffle.reference k F) (TriangleZero.reference k F)

noncomputable def size (P : Polynomial ℕ) := TriangleShuffle.budget P + TriangleZero.budget P + 1

theorem paired_size (P : Polynomial ℕ) (F : offer) (hf : Mixture (wires k) F (P.eval k)) :
    Mixture (IntervalTriangle.signals k) (paired k F) ((size P).eval k) := by
  simp only [size, Polynomial.eval_add,Polynomial.eval_one]
  exact IntervalCover.Circuit.Gates.Decode.signed
    (TableMoment.grow (TriangleShuffle.efficient k P F hf) (Nat.le_add_right _ _))
    (TableMoment.grow (TriangleZero.efficient k P F hf) (Nat.le_add_left _ _))

end

end FormalProof4FHE.LWE.GSWOneCircular.CoupledVote

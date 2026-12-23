import FormalProof4FHE.LWE.GSWOneCircularParity

/-! # Joint LWE simulation with one selected parity per pair of secret bits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Parity
open Prediction Restriction GSWSelfKey GSWSampling GSWStoredSecurityView

variable {q d n m : ℕ} [NeZero q]
local notation "Batch" => BatchTranscript (ZMod q) n m
variable (e : Fin d ⊕ Fin d ≃ Fin n) (u v : Bits d)
variable (χ : ProbComp (ZMod q))
  (K : Bits d → BatchTranscript (ZMod q) n m → ProbComp Bool)

def padWith (X : BatchTranscript (ZMod q) d m) : ProbComp Bool := do
  let b ← $ᵗ Bits d
  let B ← $ᵗ Masks q d m
  K (publicBits u v b)
    (maskPerm e u v b (X.1,B), X.2 + vecMul (binaryEmbed b) B)

theorem realWith :
    evalDist (LearningWithErrors.realExperiment (binary d m χ) (padWith e u v K)) =
      evalDist (Pair.instanceDraw n m χ >>= fun x ↦ K (sketch e u v x.1) x.2) := by
  simp only [LearningWithErrors.realExperiment, LearningWithErrors.distr, binary,
    embeddedBatchProblem, Pair.instanceDraw, padWith, bind_assoc, pure_bind]
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← split_draw (keys e u v)]
  refine evalDist_bind_congr' _ fun a ↦ ?_
  rw [rotate]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  conv_rhs => rw [← split_draw (maskPerm e u v b)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  rw [phase, sketch_eq, add_right_comm]

theorem uniformWith :
    evalDist (LearningWithErrors.randomExperiment (binary d m χ) (padWith e u v K)) =
      evalDist (do
        let b ← $ᵗ Bits d
        let X ← $ᵗ Batch
        K (publicBits u v b) X) := by
  simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr, binary,
    embeddedBatchProblem, padWith, bind_assoc, pure_bind]
  rw [rotate]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  conv_rhs => rw [← split_draw (Equiv.refl Batch), ← split_draw (maskPerm e u v b)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  let E := Equiv.addRight (vecMul (binaryEmbed b) B)
  exact evalDist_bind_bijective_uniform_cross E E.bijective
    (fun y ↦ K (publicBits u v b) (maskPerm e u v b (A,B),y))

variable (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

variable (T S : Bits d → Bits n → BatchTranscript (ZMod q) n (errorCount g n p))

def shifted (z : Bits d) (X : Raw) : ProbComp Bool := do
  let r ← $ᵗ Bits n
  D (storeTranscript g (X + T z r))

def game := Pair.instanceDraw n M χ >>= fun x ↦ shifted g p D T (sketch e u v x.1) x.2

def test := padWith e u v (shifted g p D T)

theorem common :
    evalDist (LearningWithErrors.randomExperiment (binary d M χ) (test e u v g p D T)) =
      evalDist (do
        let _ ← $ᵗ Bits d
        let X ← $ᵗ Raw
        liftObserver g n p D X) := by
  unfold test
  rw [uniformWith]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  unfold shifted
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits n) (by simp)]
  refine evalDist_bind_congr' _ fun r ↦ ?_
  let E := Equiv.addRight (T (publicBits u v b) r)
  exact evalDist_bind_bijective_uniform_cross E E.bijective (liftObserver g n p D)

def reduction := Prefix.contrast (test e u v g p D T) (test e u v g p D S)

theorem exact_cost :
    (game e u v χ g p D T).boolDistAdvantage (game e u v χ g p D S) =
      2 * LearningWithErrors.realAdvantage (binary d M χ) (reduction e u v g p D T S) :=
  Prefix.contrast_eq χ _ _ _ _ (realWith e u v χ (shifted g p D T))
    (realWith e u v χ (shifted g p D S))
    ((common e u v χ g p D T).trans (common e u v χ g p D S).symm)

end FormalProof4FHE.LWE.GSWOneCircular.Parity

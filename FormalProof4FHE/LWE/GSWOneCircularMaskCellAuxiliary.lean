import FormalProof4FHE.LWE.GSWOneCircularMaskCellJoint

/-! # Exact distribution and entries of the auxiliary-input challenge -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell
open Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView

variable {q n : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "Coins" => Fin (errorCount g n p) → ZMod q
local notation "J" => jointLayout g n p

def replaceBody (c : Fin M) (b : Bool) (y : ZMod q) (X : Raw) : Raw :=
  (X.1, fun u ↦ if b = true ∧ u = c then y else X.2 u)

def draw (c : Fin M) (b : Bool) : ProbComp Raw := do
  let s ← $ᵗ Bits n
  let X ← Twin.fixed χ M s
  let y ← $ᵗ ZMod q
  return replaceBody g p c b y (X + puncture g p s c)

theorem draw_eq (c : Fin M) (b : Bool) :
    evalDist (sample χ g p c b) = evalDist (draw χ g p c b) := by
  unfold sample draw
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun X ↦ ?_
  let E := Equiv.addLeft ((X + puncture g p s c).2 c)
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun y ↦ ?_
  have he : X + puncture g p s c + bump g p c (if b then y else 0) =
      replaceBody g p c b (E y) (X + puncture g p s c) := by
    apply Prod.ext
    · simp [replaceBody, bump]
    · funext u
      by_cases h : u = c <;> cases b <;> simp [replaceBody, bump, h, E, add_assoc]
  rw [he]

def column (X : Raw) (c : Fin M) := (fun i ↦ X.1 i c, X.2 c)

theorem selected (s : Bits n) (c : Fin M) (b : Bool) (y : ZMod q) (X : Raw) :
    column g p (replaceBody g p c b y (X + puncture g p s c)) c =
      (fun i ↦ X.1 i c, if b then y else X.2 c) := by
  simp only [column, replaceBody, Prod.fst_add, Prod.snd_add, Matrix.add_apply]
  simp [puncture]

theorem untouched (s : Bits n) (c u : Fin M) (hu : u ≠ c) (b : Bool) (y : ZMod q) (X : Raw) :
    column g p (replaceBody g p c b y (X + puncture g p s c)) u =
      column g p (X + stamp g p s) u := by
  simp only [column, replaceBody, Prod.fst_add, Prod.snd_add, Matrix.add_apply]
  simp [puncture, hu]

variable [NeZero (errorCount g n p)]

def auxiliary (b : Bool) : ProbComp (Fin M × Raw) := do
  let c ← $ᵗ Fin M
  let X ← draw χ g p c b
  return (c, X)

theorem auxiliary_eq (b : Bool) :
    evalDist (joint (n := n) χ g p b) = evalDist (auxiliary (n := n) χ g p b) := by
  unfold joint auxiliary
  refine evalDist_bind_congr' _ fun c ↦ ?_
  exact SharedRandomness.evalDist_bind_eq_of_evalDist_eq (draw_eq χ g p c b) _

theorem auxiliary_reduction :
    delta (real g n p χ) (zero g n p χ) D =
      2 * (M:ℝ)^2 * delta (auxiliary (n := n) χ g p false) (auxiliary (n := n) χ g p true)
        (distinguish g p D) +
      2 * delta (LearningWithErrors.distr (binary n M χ))
        (LearningWithErrors.uniformDistr (binary n M χ)) (challenge g p D) := by
  have he (b : Bool) : score (auxiliary (n := n) χ g p b) (distinguish g p D) =
      score (joint (n := n) χ g p b) (distinguish g p D) := by
    unfold score
    rw [probOutput_congr rfl (SharedRandomness.evalDist_bind_eq_of_evalDist_eq
      (auxiliary_eq (n := n) χ g p b) (distinguish g p D))]
  rw [← ordinary_reduction, ordinaryGap]
  unfold delta
  rw [he, he]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell

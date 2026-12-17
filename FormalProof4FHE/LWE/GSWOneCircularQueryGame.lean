import FormalProof4FHE.LWE.GSWOneCircularQuery

/-! # A reusable public parity predictor on one triangular input -/

open OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Query
open Recycle High Prediction BinaryGuessCheck

variable {q d : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool) (h : ℕ)
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)

def joint (d : ℕ) : ProbComp (Bits d × BatchTranscript (ZMod q) d (d.choose 2)) := do
  let s ← $ᵗ Bits d
  let f ← ProbComp.sampleIID (d.choose 2) χ
  let A ← $ᵗ Table (Vec q d) (d.choose 2)
  return (s, fixed s a f A)

theorem projection : evalDist (Prod.snd <$> joint a χ d) = evalDist (Triangle.source a χ d) := by
  simp only [joint, fixed, Triangle.source, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind]

variable (j k : ℕ) (u : Bits d)

def checkBit (b : Bool) (X : Raw) :=
  probe a h j k K (changeMask u a h j k X) b

def context := (fun x ↦ (label x.1 u, x.2)) <$> joint a χ d

theorem response (b : Bool) :
    evalDist (context a χ u >>= fun x ↦ checkBit a K h j k u (xor x.1 b) x.2) =
      evalDist (trial a χ K h j k b) := by
  simp only [context, joint, trial, Triangle.source, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  have he := probe_law s u a h j k K f (xor (label s u) b)
  rw [show xor (label s u) (xor (label s u) b) = b by simp] at he
  exact he

theorem local_law :
    evalDist (BinaryGuessCheck.game (context a χ u) true (checkBit a K h j k u)) =
      evalDist (success a χ K h j k) := by
  have hc : evalDist (correctCheck (context a χ u) (checkBit a K h j k u)) =
      evalDist (trial a χ K h j k false) := by
    simpa [correctCheck] using response a χ K h j k u false
  have hw : evalDist (wrongCheck (context a χ u) (checkBit a K h j k u)) =
      evalDist (trial a χ K h j k true) := by
    simpa [wrongCheck] using response a χ K h j k u true
  rw [evalDist_game_true]
  unfold success signedChoice
  refine evalDist_bind_congr' _ fun b ↦ ?_
  cases b
  · exact evalDist_map_eq_of_evalDist_eq hw (! ·)
  · exact hc

variable (L : ℕ) [NeZero L]

def oracle (X : Raw) (v : Bits d) : ProbComp Bool := do
  let i ← $ᵗ Fin (h.choose 2 + 1)
  let t ← $ᵗ Fin L
  tester true (checkBit a K h i.val t.val v) X

def correct (X : Bits d × Raw) (v : Bits d) : ProbComp Bool := do
  let b ← oracle a K h L X.2 v
  return decide (b = label X.1 v)

theorem fixed_law :
    evalDist (joint a χ d >>= fun X ↦ correct a K h L X u) = evalDist (predict a χ K h L) := by
  simp only [correct, oracle, High.predict, randomDigit, bind_assoc]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun i ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun t ↦ ?_
  rw [← local_law a χ K h i.val t.val u]
  simp only [BinaryGuessCheck.game, context, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind]

def randomCheck (X : Bits d × Raw) := ($ᵗ Bits d) >>= correct a K h L X

theorem random_law :
    evalDist (joint a χ d >>= randomCheck a K h L) = evalDist (predict a χ K h L) := by
  unfold randomCheck
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits d) (by simp)]
  exact evalDist_bind_congr' _ fun v ↦ fixed_law a χ K h v L

end FormalProof4FHE.LWE.GSWOneCircular.Query

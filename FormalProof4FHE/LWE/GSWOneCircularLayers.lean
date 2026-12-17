import FormalProof4FHE.LWE.GSWOneCircularDouble

/-! # One randomly shifted digit of one triangular body -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.High
open Recycle

variable {q d : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool) (h j : ℕ)
local notation "N" => d.choose 2

def noise (k : ℕ) (z : Vec q N) (w : ZMod q) : Vec q N :=
  fun i ↦ if i.val = j ∧ j < h.choose 2 then 2^(a+k) * w else shift a (min j (h.choose 2)) z i

def layer (k : ℕ) : ProbComp Bool := do
  let X ← Triangle.source a χ d
  let z ← $ᵗ Vec q N
  let w ← $ᵗ ZMod q
  K (X.1, X.2 + noise a h j k z w)

def trial (k : ℕ) (b : Bool) : ProbComp Bool := do
  let X ← Triangle.source a χ d
  let z ← $ᵗ Vec q N
  let w ← $ᵗ ZMod q
  K (X.1, X.2 + noise a h j k z (2*w + bit b))

theorem high_law (L : ℕ) (hz : (2 : ZMod q)^(a+L) = 0) :
    evalDist (layer a χ K h j L) = evalDist (firstStage a χ K h j) := by
  unfold layer firstStage stage applyShift
  refine evalDist_bind_congr' _ fun X ↦ ?_
  refine evalDist_bind_congr' _ fun z ↦ ?_
  have he (w : ZMod q) : noise a h j L z w = shift a (min j (h.choose 2)) z := by
    funext i
    unfold noise
    split
    next hi => simp [hz, shift, hi.1]
    · rfl
  simp only [he]
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

def select (z : Vec q N) := ∑ i : Triangle.Index d, if i.val = j then z i else 0

def point (w : ZMod q) : Vec q N := fun i ↦ if i.val = j then w else 0

omit [NeZero q] in
theorem noise_zero (z : Vec q N) (w : ZMod q) :
    noise a h j 0 z (select j z + w) =
      shift a (min (j+1) (h.choose 2)) (z + point j w) := by
  funext i
  by_cases hi : i.val = j
  · subst j
    have hsel : select i.val z = z i := by simp [select, Fin.val_inj]
    by_cases ht : i.val < h.choose 2
    · simp [noise, hsel, ht, shift, point]
    · simp [noise, ht, shift]
  · have ht : i.val < min j (h.choose 2) ↔ i.val < min (j+1) (h.choose 2) := by omega
    simp only [noise, shift, hi, false_and, ite_false, ht, Pi.add_apply, point, add_zero]

theorem low_law :
    evalDist (layer a χ K h j 0) = evalDist (firstStage a χ K h (j+1)) := by
  unfold layer firstStage stage applyShift
  refine evalDist_bind_congr' _ fun X ↦ ?_
  trans evalDist (do
    let z ← $ᵗ Vec q N
    let w ← $ᵗ ZMod q
    K (X.1, X.2 + shift a (min (j+1) (h.choose 2)) (z + point j w)))
  · refine evalDist_bind_congr' _ fun z ↦ ?_
    let E := Equiv.addLeft (select j z)
    conv_lhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
    refine evalDist_bind_congr' _ fun w ↦ ?_
    rw [show E w = select j z + w from rfl, noise_zero]
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ ZMod q) (by simp)]
  refine evalDist_bind_congr' _ fun w ↦ ?_
  let E := Equiv.addRight (point (d := d) j w)
  exact evalDist_bind_bijective_uniform_cross E E.bijective
    (fun z ↦ K (X.1, X.2 + shift a (min (j+1) (h.choose 2)) z))

theorem fair_law (k : ℕ) :
    evalDist (($ᵗ Bool) >>= trial a χ K h j k) = evalDist (layer a χ K h j k) := by
  unfold trial layer
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun X ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun z ↦ ?_
  exact double_law (fun w ↦ K (X.1, X.2 + noise a h j k z w))

theorem false_law (k : ℕ) :
    trial a χ K h j k false = layer a χ K h j (k+1) := by
  have he (z : Vec q N) (w : ZMod q) :
      noise a h j k z (2*w + bit false) = noise a h j (k+1) z w := by
    funext i
    simp [noise, bit, ← Nat.add_assoc, pow_succ, mul_assoc]
  simp only [layer, trial, he]

def success (k : ℕ) := BinaryGuessCheck.signedChoice
  (trial a χ K h j k false) (trial a χ K h j k true)

noncomputable def rate (k : ℕ) := (Pr[= true | layer a χ K h j k]).toReal

theorem bias (k : ℕ) :
    (Pr[= true | success a χ K h j k]).toReal - 1/2 =
      rate a χ K h j (k+1) - rate a χ K h j k := by
  unfold success rate
  rw [BinaryGuessCheck.probOutput_true_signedChoice, ← probOutput_congr rfl (fair_law a χ K h j k),
    probOutput_bind_uniformBool, ENNReal.toReal_div,
    ENNReal.toReal_add probOutput_ne_top probOutput_ne_top, ENNReal.toReal_ofNat, false_law]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.High

import FormalProof4FHE.LWE.GSWOneCircularMaskCellPuncture

/-! # One ordinary column versus a uniform body in the punctured key -/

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

def bump (c : Fin M) (y : ZMod q) : Raw :=
  (0, fun u ↦ if u = c then y else 0)

theorem uniform_cancel (s : Bits n) (c : Fin M) (z : ZMod q) (U : Raw) :
    (𝔼 y, contrast χ g p D s c z (U + bump g p c y)) = 0 := by
  unfold contrast
  rw [Finset.expect_sub_distrib, sub_eq_zero]
  let E := Equiv.addRight (phase g p s c z c)
  refine Fintype.expect_equiv E _ _ fun y ↦ ?_
  apply absorb
  have he : (bump g p c (E y)).2 = (bump g p c y).2 + phase g p s c z := by
    funext u
    by_cases hu : u = c <;> simp [hu, bump, E, phase]
  simp only [Prod.fst_add, Prod.snd_add, vecMul_add, phase_eq, bodies, he]
  simp only [bump]
  abel

def sample (c : Fin M) (randomize : Bool) : ProbComp Raw := do
  let s ← $ᵗ Bits n
  let y ← $ᵗ ZMod q
  let X ← Twin.fixed χ M s
  return X + puncture g p s c + bump g p c (if randomize then y else 0)

def readColumn (c : Fin M) (H : Raw) (X : Raw) :=
  liftObserver g n p D (X + repair g p c + H)

theorem sample_score (c : Fin M) (b : Bool) (H : Raw) :
    score (sample χ g p c b) (readColumn g p D c H) =
      𝔼 s, 𝔼 y, score (Twin.fixed χ M s) (offset g p D
        (puncture g p s c + repair g p c + bump g p c (if b then y else 0) + H)) := by
  unfold score sample
  simp only [bind_assoc, pure_bind]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have he (X : Raw) : readColumn g p D c H
      (X + puncture g p s c + bump g p c (if b then y else 0)) =
      offset g p D (puncture g p s c + repair g p c + bump g p c (if b then y else 0) + H) X := by
    unfold readColumn offset
    congr 1
    abel
  simp_rw [he]

def compareAt (c : Fin M) (z : ZMod q) :=
  signed 0 (readColumn g p D c 0) (readColumn g p D c (shift g p {c} (fun _ ↦ z)))

theorem gap_at (c : Fin M) (z : ZMod q) :
    2 * delta (sample χ g p c false) (sample χ g p c true) (compareAt g p D c z) =
      𝔼 s, contrast χ g p D s c z (stamp g p s) := by
  have ht (b : Bool) :
      score (sample χ g p c b) (readColumn g p D c 0) -
      score (sample χ g p c b) (readColumn g p D c (shift g p {c} (fun _ ↦ z))) =
      𝔼 s, 𝔼 y, contrast χ g p D s c z
        (puncture g p s c + repair g p c + bump g p c (if b then y else 0)) := by
    rw [sample_score, sample_score, ← Finset.expect_sub_distrib]
    simp only [← Finset.expect_sub_distrib, add_zero, contrast]
  have hz : bump g p c 0 = 0 := by ext <;> simp [bump]
  have hf := ht false
  have hu := ht true
  simp only [Bool.false_eq_true, ite_false, hz, add_zero, Finset.expect_const Finset.univ_nonempty,
    ← replace_column] at hf
  simp only [ite_true, uniform_cancel, Finset.expect_const Finset.univ_nonempty] at hu
  rw [compareAt, delta_signed, delta, delta, ← hf]
  linear_combination -hu

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell

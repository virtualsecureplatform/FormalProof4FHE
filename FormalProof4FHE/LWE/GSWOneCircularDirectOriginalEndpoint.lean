import FormalProof4FHE.LWE.GSWOneCircularDirectOriginal

/-! # Simulating the last stage by a public translation of ordinary LWE -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original
open GSWSampling GSWSelfKey Prediction Restriction Interaction GSWQuadraticPreimageGSW Extrapolate
  BinaryGuessCheck

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

def reindex (s : Bits n) : Equiv.Perm (Tape n) :=
  Equiv.piCongrRight fun v ↦ Parity.flipBy (fun i ↦ if i = v then false else s i)

theorem guesses_eq (s : Bits n) (r : Tape n) (v : Fin n) :
    guessAt s (enlarge (active n r v) v s (r v v)) = reindex s r v := by
  funext i
  by_cases hi : i = v
  · subst i
    cases h : r v v <;> cases hs : s v <;>
      simp [enlarge, active, reindex, guessAt, Parity.flipBy, Parity.combine, h, hs]
  by_cases hb : r v v = s v <;>
    simp [enlarge, active, reindex, guessAt, Parity.flipBy, Parity.combine, hb, hi, v.isLt]

def patch (r : Tape n) : Raw :=
  (fun i c ↦ (owner g p c).elim 0 fun v ↦ (correction g p (r v)).1 i c,
   fun c ↦ (owner g p c).elim 0 fun v ↦ (correction g p (r v)).2 c)

theorem final_phase (s : Bits n) (r : Tape n) :
    target g p n r s = vecMul (binaryEmbed s) (patch g p (reindex s r)).1 -
      (patch g p (reindex s r)).2 := by
  funext c
  cases h : owner g p c with
  | none =>
    have hz : signal g p s ∅ c = 0 := by
      revert h
      refine Fin.addCases (m := p) (n := columns g n) (fun i _ ↦ public_zero g p s ∅ i)
        (fun k ↦ ?_) c
      simp [owner]
    simp [target, h, hz, patch, vecMul, dotProduct]
  | some v =>
    have he := congrFun (Direct.phase g p s (enlarge (active n r v) v s (r v v))) c
    rw [guesses_eq] at he
    simpa [target, h, patch, vecMul] using he

variable (χ : ProbComp (ZMod q)) (D : Observer g n p)

def move (r : Tape n) (X : Raw) := liftObserver g n p D (X - patch g p r)

def endpoint := Color.mix (move g p D)

theorem simulated (s : Bits n) (r : Tape n) :
    evalDist (Twin.fixed χ M s >>= move g p D (reindex s r)) =
      evalDist (Twin.fixed χ M s >>= view g p n r D s) := by
  simp only [Twin.fixed, bind_assoc, pure_bind]
  let E := Equiv.subRight (patch g p (reindex s r)).1
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  have hE : E A = A - (patch g p (reindex s r)).1 := rfl
  unfold move view
  rw [hE, vecMul_sub, final_phase, show (A, vecMul (binaryEmbed s) A + f) -
      patch g p (reindex s r) = (A - (patch g p (reindex s r)).1,
      vecMul (binaryEmbed s) A + f - (patch g p (reindex s r)).2) from rfl]
  congr 3
  dsimp only
  abel

theorem uniform :
    score ($ᵗ Raw) (endpoint g p D) = score ($ᵗ Raw) (liftObserver g n p D) := by
  rw [endpoint, Square.mix_score]
  refine Eq.trans ?_ (Finset.expect_const (s := Finset.univ (α := Tape n)) Finset.univ_nonempty _)
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  let E := Equiv.subRight (patch g p r)
  unfold score
  rw [probOutput_congr rfl (show evalDist (($ᵗ Raw) >>= move g p D r) =
    evalDist (($ᵗ Raw) >>= liftObserver g n p D) from
      evalDist_bind_bijective_uniform_cross E E.bijective _)]

noncomputable def stage (s : Bits n) (j : ℕ) :=
  𝔼 r, score (Twin.fixed χ M s) (view g p j r D s)

theorem last (s : Bits n) :
    stage g p χ D s n = score (Twin.fixed χ M s) (endpoint g p D) := by
  rw [stage, endpoint, Square.mix_score]
  refine Fintype.expect_equiv (reindex s) _ _ fun r ↦ ?_
  unfold score
  rw [probOutput_congr rfl (simulated g p χ D s r)]

theorem first (s : Bits n) :
    stage g p χ D s 0 = score (Twin.fixed χ M s) (observe g p D s ∅) := by
  unfold stage
  refine Eq.trans ?_ (Finset.expect_const (s := Finset.univ (α := Tape n)) Finset.univ_nonempty _)
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  have h : target g p 0 r s = signal g p s ∅ := by
    funext c
    cases ho : owner g p c with
    | none => simp [target, ho]
    | some v =>
      have ht : (enlarge (active 0 r v) v s (r v v)).card ≤ 1 := by
        unfold enlarge
        split <;> simp [active]
      simp [target, ho, singleton_signal g p s _ ht]
  congr 1
  funext X
  simp only [view, h, observe]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original

module
public import FormalProof4FHE.HasteBoots.HayateTransitions
public import VCVio.EvalDist.ProbabilityBounds

@[expose] public section
/-!
# Acceptance in the interactive experiment with fresh verifier tapes

A prover can choose its input together with private state, retain
arbitrary state across rounds and see all previous tapes. The
one-round restoration bound holds even after conditioning on the next
prover message. The interaction pays that bound once per verifier move.
The Fiat–Shamir experiment uses a different probability space.
-/
namespace FormalProof4FHE.HasteBoots.HayateAdaptive

open HayateKnowledge (History Verifier canonical faithful)
open HayateTransitions (error uniform)
open HayateProfiles (Tape)
open HayateCircuit (Claim)
open HayateSecurity (fails)
open OracleSpec OracleComp MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

abbrev Strategy (M S : Type) (k : ℕ) :=
  Claim k → S → History M → ProbComp (M × S)

variable {M S A : Type} {k : ℕ} {bs : List Bool}
    (v : Verifier M k) (p : Strategy M S k) (c : Claim k)

def converse : ℕ → S → History M → ProbComp (History M)
  | 0, _, h => pure h
  | n+1, s, h => do
    let z ← p c s h
    let y ← $ᵗ Tape
    converse n z.2 (h ++ [(z.1,y)])

def holds (h : History M) := ∃ w, v.state c h none w

theorem next (ok : v.RRBR) (h : History M) (m : M)
    (early : h.length < v.rounds) (dead : ¬ holds v c h) :
    Pr{let y ← $ᵗ Tape}[holds v c (h ++ [(m,y)])] ≤ error := by
  apply uniform
  apply le_trans _ (ok.2.2.2 c h m early)
  apply Verifier.fraction_mono
  rintro y ⟨w,after⟩
  exact ⟨w,ok.2.1 _ _ m _ early (fun before => dead ⟨_,before⟩),after⟩

theorem remaining (ok : v.RRBR) (n : ℕ) (s : S) (h : History M)
    (size : h.length + n = v.rounds) (dead : ¬ holds v c h) :
    Pr{let t ← converse p c n s h}[v.accept c t] ≤ n * error := by
  induction n generalizing s h with
  | zero =>
    have no : ¬ v.accept c h := fun a =>
      dead ⟨canonical c,(ok.2.2.1 c h _ (by simpa using size)).mpr a⟩
    simp [converse,no]
  | succ n ih =>
    rw [converse]
    apply prEvent_bind_le_of_forall_le
    intro z
    have early : h.length < v.rounds := by omega
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    apply le_trans _ (add_le_add_left (next v c ok h z.1 early dead) (n * error))
    apply prEvent_bind_le_prEvent_add
    intro y miss
    exact ih _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) miss

theorem start (ok : v.RRBR) (bad : fails c) : ¬ holds v c [] := by
  rintro ⟨w,hw⟩
  have trace := faithful _ _ ((ok.1 _ _).mp hw)
  obtain ⟨output,extract⟩ := c.result trace
  exact bad.elim (· output) (fun h => h.elim (· extract) (· trace))

def interaction (setup : ProbComp (Claim k × S)) : ProbComp (Claim k × History M) := do
  let z ← setup
  let h ← converse p z.1 v.rounds z.2 []
  return (z.1,h)

theorem adaptive (ok : v.RRBR) (setup : ProbComp (Claim k × S)) :
    Pr{let z ← interaction v p setup}[v.accept z.1 z.2 ∧ fails z.1] ≤ v.rounds * error := by
  unfold interaction
  apply prEvent_bind_le_of_forall_le
  rintro ⟨x,s⟩
  by_cases bad : fails x
  · simpa [bad,prEvent_norm] using
      remaining v p x ok v.rounds s [] (by simp) (start v x ok bad)
  simp [prEvent_norm,bad]

theorem total (a : HayateInteraction.Game M A k bs) (estimate : HayateCompiler.Estimate a)
    (setup : ProbComp (Claim k × S)) :
    Pr{let z ← interaction a.verifier p setup}[a.verifier.accept z.1 z.2 ∧ fails z.1] ≤
      ENNReal.ofReal (1 / (2:ℝ)^247) := by
  apply (adaptive _ p estimate.1 setup).trans
  have rounds : (a.verifier.rounds : ℝ≥0∞) ≤ ((2^19:ℕ) : ℝ≥0∞) :=
    Nat.cast_le.mpr estimate.2.1
  apply le_trans (mul_le_mul_of_nonneg_right rounds (show 0 ≤ error from bot_le))
  rw [error,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num

end
end FormalProof4FHE.HasteBoots.HayateAdaptive

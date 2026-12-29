module
public import VCVio.CryptoFoundations.RoundByRound
public import FormalProof4FHE.HasteBoots.HayateCompiler

@[expose] public section
/-!
# VCVio round-by-round games with the HayateBoots knowledge extractor

The challenge is sampled by the uniform probability computation on a
whole tape. Each context carries an exact-length history. We instantiate
the witness transition experiment and, separately, the extensional
per-message extraction conditions. The latter game has a singleton
final prover message because the final check uses the last verifier
response. Neither experiment assigns a cost to the extractor.
-/
namespace FormalProof4FHE.HasteBoots.HayateTransitions

open HayateKnowledge (History Verifier Witness canonical relation)
open HayateProfiles (Tape)
open HayateCircuit (Claim)
open HayateTape (fraction real_uniform)
open OracleSpec OracleComp MeasureTheory
open RoundByRound (KnowledgeTransitionFamily KnowledgeExtractionFamily)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

structure Context (M : Type) (k i : ℕ) where
  input : Claim k
  past : History M
  size : past.length = i

variable {M A : Type} {k n : ℕ} {bs : List Bool}

def Context.next (h : Context M k n) (m : M) (y : Tape) : Context M k (n+1) :=
  ⟨h.input,h.past ++ [(m,y)],by simp [h.size]⟩

def error := ENNReal.ofReal (1/(2:ℝ)^266)

theorem uniform (event : Tape → Prop) (small : fraction event ≤ 1/(2:ℝ)^266) :
    Pr{let y ← $ᵗ Tape}[event y] ≤ error := by
  rw [← ENNReal.ofReal_toReal (prEvent_ne_top _),real_uniform]
  exact ENNReal.ofReal_le_ofReal small

variable (v : Verifier M k)

def transitions : KnowledgeTransitionFamily (Fin v.rounds)
    (fun i => Context M k i.val × M) where
  Challenge _ := Tape
  WitnessBefore _ := Witness k
  WitnessAfter _ := Witness k
  sampleChallenge _ := $ᵗ Tape
  extractBefore _ z y := Verifier.extract z.1.input (z.1.past ++ [(z.2,y)])
  preState _ z := v.state z.1.input z.1.past (some z.2)
  postState _ z y := v.state z.1.input (z.1.past ++ [(z.2,y)]) none

theorem bounded (ok : v.RRBR) : (transitions v).IsBounded (fun _ => error) := by
  rw [KnowledgeTransitionFamily.isBounded_iff]
  rintro i ⟨z,m⟩
  exact uniform (v.restoration z.input z.past m)
    (ok.2.2.2 _ _ _ (z.size.trans_lt i.isLt))

/-- A direct-extraction game starts in the doomed set even for a true
    input. On such an input the public extractor already works. -/
def doomed (h : Context M k n) :=
  n = 0 ∨ ¬ v.state h.input h.past none (canonical h.input)

def direct : KnowledgeExtractionFamily v.rounds where
  Statement := Claim k
  Witness := Witness k
  Context i := Context M k i.val
  Message _ := M
  Challenge _ := Tape
  FinalMessage := Unit
  challengeSampleable _ := inferInstanceAs (SampleableType Tape)
  statement _ z := z.input
  initialContext c := ⟨c,[],rfl⟩
  extend _ := Context.next
  statement_initial _ := rfl
  statement_extend _ _ _ _ := rfl
  doomed _ := doomed v
  extract _ z _ := canonical z.input
  relation := relation
  rejects z _ := ¬ v.accept z.input z.past

theorem initial : (direct v).InitialCondition := fun _ => Or.inl rfl

theorem terminal (ok : v.RRBR) : (direct v).TerminalCondition := by
  intro z _ dead accepted
  have no := dead.resolve_left v.positive.ne'
  exact no ((ok.2.2.1 _ _ _ z.size).mpr accepted)

theorem escape (ok : v.RRBR) (i : Fin v.rounds) (z : Context M k i.val) (m : M)
    (dead : doomed v z) (bad : ¬ relation z.input (canonical z.input)) (y : Tape)
    (h : ¬ doomed v (z.next m y)) : v.restoration z.input z.past m y := by
  have before : ¬ v.state z.input z.past none (canonical z.input) := by
    rcases dead with early|no
    · rw [List.length_eq_zero_iff.mp (z.size.trans early)]
      exact mt (ok.1 _ _).mp bad
    exact no
  exact ⟨canonical z.input,ok.2.1 _ _ m _ (z.size.trans_lt i.isLt) before,
    of_not_not (fun no => h (Or.inr no))⟩

theorem extraction (ok : v.RRBR) : (direct v).ExtractionCondition (fun _ => error) := by
  intro i z m dead large
  by_contra bad
  have small := ok.2.2.2 z.input z.past m (z.size.trans_lt i.isLt)
  exact (not_lt_of_ge (uniform (fun y => ¬ doomed v (z.next m y))
    ((Verifier.fraction_mono _ _ (escape v ok i z m dead bad)).trans small))) large

theorem extensional (ok : v.RRBR) : (direct v).ExtensionalConditions (fun _ => error) :=
  ⟨initial v,terminal v ok,extraction v ok⟩

theorem games (a : HayateInteraction.Game M A k bs) (estimate : HayateCompiler.Estimate a) :
    (transitions a.verifier).IsBounded (fun _ => error) ∧
    (direct a.verifier).ExtensionalConditions (fun _ => error) ∧
    (direct a.verifier).toKnowledgeTransitionFamily.IsBounded (fun _ => error) :=
  ⟨bounded _ estimate.1,extensional _ estimate.1,
    ((direct a.verifier).extractionCondition_iff_isBounded _).mp (extraction _ estimate.1)⟩

end
end FormalProof4FHE.HasteBoots.HayateTransitions

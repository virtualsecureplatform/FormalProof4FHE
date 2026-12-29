module
public import FormalProof4FHE.HasteBoots.HayateEvaluator
public import FormalProof4FHE.HasteBoots.HayateAdaptive

@[expose] public section
/-!
# Public batch extraction for HayateBoots

The evaluator only needs the gate statements. The decision to
return the traces also checks the submitted accumulators and final
ciphertexts. Every satisfying witness is identical to this result.
No transcript search, list-decoding oracle or secret key is used.
-/
namespace FormalProof4FHE.HasteBoots.HayateExtractor

open HayateKnowledge (History Witness Verifier relation canonical witness faithful)
open HayateCircuit (Claim)
open HayateEvaluator (tabulate read tabulate_eq trace trace_eq)
open HayateProfiles (Tape)
open HayateSecurity (fails Public Check Sound)
open HayateFiatShamir (success)
open Protocol15BatchSecurity (GoldPbsBatchInstance)
open OracleSpec OracleComp MeasureTheory Quantum
open scoped ENNReal
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

variable {k : ℕ}

/-- Evaluate the batch once, including the entire blind rotation
    trace at each gate. -/
def batch (b : GoldPbsBatchInstance k) :=
  tabulate (fun i => let x := b.gate i
                     trace 8 5 x.stride x.key x.input)

def evaluate (b : GoldPbsBatchInstance k) : Witness k := read (batch b)

def output (w : Witness k) (i : Fin k) :=
  NativeKeySwitch.extract (show 728 ≤ 1024 by decide) (w i).finalStage.switched

def issue (b : GoldPbsBatchInstance k) : Claim k :=
  let data := batch b
  ⟨b,fun i => (read data i).accumulator,output (read data)⟩

variable (c : Claim k)

def recover : Option (Witness k) :=
  let data := batch c.statement
  if ∀ i, (read data i).accumulator = c.handoff i ∧ output (read data) i = c.outputs i then
    some (read data)
  else none

theorem same : evaluate c.statement = canonical c := by
  simp only [evaluate,batch,tabulate_eq,trace_eq]
  rfl

theorem identify (w : Witness k) (h : relation c w) : evaluate c.statement = w := by
  rw [same]
  funext i
  exact (HayateGate.Trace.agrees (h i).2).symm

theorem backward {M : Type} (h : History M) (w : Witness k) :
    Verifier.extract c h w = evaluate c.statement :=
  (same c).symm

theorem complete (b : GoldPbsBatchInstance k) : relation (issue b) (evaluate b) := by
  intro i
  refine ⟨rfl,?_⟩
  simp only [issue,output,evaluate,batch,tabulate_eq]
  exact HayateEvaluator.valid _ _ _ _ _ _

theorem sound (w : Witness k) : recover c = some w ↔ relation c w := by
  constructor
  · intro ok
    unfold recover at ok
    dsimp only at ok
    split at ok
    · next pass =>
      obtain rfl := Option.some.inj ok
      intro i
      refine ⟨(pass i).1,?_⟩
      rw [← (pass i).2]
      exact (complete c.statement i).2
    contradiction
  intro h
  have eq := identify c w h
  unfold evaluate at eq
  unfold recover
  dsimp only
  rw [ite_eq_left]
  · rw [eq]
  intro i
  rw [eq]
  obtain ⟨acc,_,_,_,out⟩ := h i
  exact ⟨acc,out.symm⟩

theorem issued (b : GoldPbsBatchInstance k) : recover (issue b) = some (evaluate b) :=
  (sound _ _).mpr (complete b)

theorem unique (w u : Witness k) (h : relation c w) (h' : relation c u) : w = u :=
  (identify c w h).symm.trans (identify c u h')

theorem success_iff : (∃ w, recover c = some w) ↔ c.faithful := by
  constructor
  · rintro ⟨w,ok⟩
    exact faithful _ _ ((sound _ _).mp ok)
  exact fun ok => ⟨canonical c,(sound c _).mpr (witness c ok)⟩

theorem failure : recover c = none ↔ fails c := by
  constructor
  · intro miss
    refine Or.inr (Or.inr ?_)
    intro valid
    obtain ⟨w,ok⟩ := (success_iff _).mpr valid
    rw [miss] at ok
    contradiction
  intro bad
  cases h : recover c with
  | none => rfl
  | some w =>
    have traceOk := (success_iff _).mp ⟨w,h⟩
    obtain ⟨correct,extracted⟩ := c.result traceOk
    exact False.elim (bad.elim (· correct) (fun no => no.elim (· extracted) (· traceOk)))

theorem iff_issued : c.faithful ↔ c = issue c.statement := by
  constructor
  · intro ok
    have valid := witness c ok
    rw [← same c] at valid
    have ha : c.handoff = fun i => (evaluate c.statement i).accumulator :=
      funext (fun i => (valid i).1.symm)
    have ho : c.outputs = output (evaluate c.statement) :=
      funext (fun i => (valid i).2.2.2.2)
    rcases c with ⟨b,a,y⟩
    dsimp only at ha ho
    rw [ha,ho]
    rfl
  intro eq
  exact eq.symm ▸ faithful _ _ (complete c.statement)

theorem interactive {M S A : Type} {bs : List Bool} (p : HayateAdaptive.Strategy M S k)
    (a : HayateInteraction.Game M A k bs) (est : HayateCompiler.Estimate a)
    (setup : ProbComp (Claim k × S)) :
    Pr{let z ← HayateAdaptive.interaction a.verifier p setup}[a.verifier.accept z.1 z.2 ∧ recover z.1 = none] ≤
      ENNReal.ofReal (1 / (2:ℝ)^247) := by
  simp only [failure]
  exact HayateAdaptive.total _ _ est _

variable {D : Type} {W : QReg → Type} [Fintype D] [DecidableEq D] {L : LocalSig} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W A) (ρ : SubState A)

theorem quantum {a : Check D W k} (ok : Sound I adv ρ a) (x : Public D W k) :
    success I adv ρ (fun f l => a f l (x f l) ∧ recover (x f l) = none) ≤
      ENNReal.ofReal (1/(2:ℝ)^132) := by
  simp only [failure]
  exact ok x

end FormalProof4FHE.HasteBoots.HayateExtractor

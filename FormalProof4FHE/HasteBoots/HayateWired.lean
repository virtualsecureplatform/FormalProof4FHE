module
public import FormalProof4FHE.HasteBoots.HayateSecurity

@[expose] public section
/-!
# One joint QROM bound for wires, outputs and decryption

The submitted ciphertext on every wire is used to build the inner
PBS statement. The integrity event includes an incorrect internal
wire as well as any discrepancy in the handoffs or recovered traces.
A decryption error is
charged on the circuit's canonical evaluation only. The predicate
may test all outputs jointly.
-/
namespace FormalProof4FHE.HasteBoots.HayateWired

open HayateSecurity
open HayateCircuit (Claim)
open HayateTransform (Pair)
open HayateProfiles (Tape)
open HayateFiatShamir (success)
open HayateReplay (split_success success_mono)
open Protocol13NoPowSecurity (GoldPbsOutput)
open Protocol15BatchSecurity (GoldPbsBatchOutput)
open Protocol17PrefixAndVfheSecurity (WiredStatement WiredCorrect wiredDag_eval_sound)
open Quantum
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

structure Submission (i k o : ℕ) where
  statement : WiredStatement i k o
  wires : GoldPbsBatchOutput k
  handoff : Fin k → Pair
  outputs : Fin o → GoldPbsOutput

variable {i k o : ℕ} {D : Type} {W : QReg → Type}

namespace Submission
variable (a : Submission i k o)

def batch : Claim k :=
  ⟨a.statement.dag.batchInstance a.statement.inputs a.wires,a.handoff,a.wires⟩

def matched := k ≠ 0 ∧ ∀ j, a.outputs j = a.wires (a.statement.dag.outputWire j)
def canonical := a.statement.dag.evalOutputs a.statement.inputs
def wrong := a.wires ≠ a.statement.dag.evalWire a.statement.inputs ∨ a.outputs ≠ a.canonical

theorem failure (check : a.matched) (bad : a.wrong) : fails a.batch := by
  left
  intro h
  obtain ⟨same,out⟩ := wiredDag_eval_sound a.statement.dag a.statement.inputs a.wires
    a.outputs h check.2
  exact bad.elim (fun ne => ne (funext same)) (fun ne => ne out)

def breach := a.wrong ∨ ¬ a.batch.faithful

theorem breach_failure (check : a.matched) (bad : a.breach) : fails a.batch :=
  bad.elim (a.failure check) (fun fail => Or.inr (Or.inr fail))

end Submission

abbrev Runs (D : Type) (W : QReg → Type) (i k o : ℕ) :=
  (D → Tape) → (Σ B, W B) → Submission i k o

variable (v : Check D W k) (r : Runs D W i k o)

def accepted : Event D W := fun f l =>
  (r f l).matched ∧ v f l (r f l).batch

def externalGap (verify : Event D W) : Event D W := fun f l =>
  verify f l ∧ ¬ accepted v r f l

variable [Fintype D] [DecidableEq D] {L : LocalSig} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W A) (ρ : SubState A)

theorem trace_integrity (h : Sound I adv ρ v) :
    success I adv ρ (fun f l => accepted v r f l ∧ (r f l).breach) ≤
      ENNReal.ofReal (1/(2:ℝ)^132) := by
  refine (success_mono I adv ρ _ _ ?_).trans (h (fun f l => (r f l).batch))
  rintro f l ⟨⟨check,ok⟩,bad⟩
  exact ⟨ok,(r f l).breach_failure check bad⟩

theorem integrity (h : Sound I adv ρ v) :
    success I adv ρ (fun f l => accepted v r f l ∧ (r f l).wrong) ≤
      ENNReal.ofReal (1/(2:ℝ)^132) := by
  refine (success_mono I adv ρ _ _ ?_).trans (trace_integrity v r I adv ρ h)
  exact fun _ _ ⟨ok,bad⟩ => ⟨ok,Or.inl bad⟩

variable (verify : Event D W) (plain : (D → Tape) → (Σ B, W B) → (Fin o → GoldPbsOutput) → Prop)

def honestError : Event D W := fun f l => ¬ plain f l (r f l).canonical
def failed : Event D W := fun f l =>
  verify f l ∧ ((r f l).breach ∨ ¬ plain f l (r f l).outputs)

theorem total (h : Sound I adv ρ v) :
    success I adv ρ (failed r verify plain) ≤
      success I adv ρ (externalGap v r verify) + success I adv ρ (honestError r plain) +
      ENNReal.ofReal (1/(2:ℝ)^132) := by
  let exceptional : Event D W := fun f l => externalGap v r verify f l ∨ honestError r plain f l
  refine (split_success I adv ρ _ exceptional
    (fun f l => accepted v r f l ∧ (r f l).breach) ?_).trans
    (add_le_add (split_success I adv ρ _ _ _ (fun _ _ h => h)) (trace_integrity v r I adv ρ h))
  rintro f l ⟨ha,bad⟩
  by_cases ok : accepted v r f l
  · by_cases wrong : (r f l).breach
    · exact Or.inr ⟨ok,wrong⟩
    have eq : (r f l).outputs = (r f l).canonical := by
      by_contra ne
      exact wrong (Or.inl (Or.inr ne))
    exact Or.inl (Or.inr (fun hex => bad.resolve_left wrong (eq.symm ▸ hex)))
  exact Or.inl (Or.inl ⟨ha,ok⟩)

theorem pq128 (h : Sound I adv ρ v)
    (rest : success I adv ρ (externalGap v r verify) + success I adv ρ (honestError r plain) ≤
      ENNReal.ofReal (15/(2:ℝ)^132)) :
    success I adv ρ (failed r verify plain) ≤ ENNReal.ofReal (1/(2:ℝ)^128) := by
  refine (total v r I adv ρ verify plain h).trans ((add_le_add rest le_rfl).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end
end FormalProof4FHE.HasteBoots.HayateWired

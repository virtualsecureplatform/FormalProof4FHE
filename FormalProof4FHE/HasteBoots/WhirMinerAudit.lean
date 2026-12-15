module
public import FormalProof4FHE.HasteBoots.WhirAcceptTransfer

@[expose] public section
/-! A single accepting trace for adaptive preparation, the first winning
nonce and the joint verifier. The comparison needs no recovery oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirMinerAudit
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirLogSelection (Case Trace)
open WhirJointQueries (Seed Nonce seedPhase)
open WhirLookupRegistration (monitor monitored)
open WhirGroundQueries (answer find mine)
open WhirSeededNonce (prepare setup)
open WhirForkExecution (Check)
open WhirMinedCase (failed attempts)
open WhirAcceptTransfer (event accepted)
open scoped Classical
noncomputable section

abbrev Result := Case × Trace

def bad (x : Result) := (x.1.withMode true).missing x.2

def verify (c : Case) : Check Result :=
  monitor (c.withMode true).verifier fun l out => out.map fun _ => (c,l)

theorem flag (c : Case) (w : World) :
    w ∈ event (verify c) bad ↔ ∃ b, ¬ (c.withMode b).Certified w := by
  rw [WhirCertificateEvent.wrappers]
  simp only [event,Set.mem_ofPred_eq,verify,monitored,WhirCompactSelection.event,Case.missed]
  cases (run (c.withMode true).verifier (shared w)).run.1 <;> simp [bad]

def finish (f : ℕ → Case) : Option Nonce → Check Result
  | none => .pure none
  | some n => verify (f n.val)

theorem final_event (f : ℕ → Case) (out : Option Nonce) (w : World) :
    w ∈ event (finish f out) bad ↔
      ∃ n : Nonce, out = some n ∧ ∃ b, ¬ ((f n.val).withMode b).Certified w := by
  cases out with
  | none => simp [finish,event,run]
  | some n => simp [finish,flag]

variable {A : Type} (p : Program A) (tr : A → Transcript)
    (mode : A → Seed → Bool) (pick : A → Seed → ℕ → Case)

def audit (limit : Trace → ℕ) : Check Result :=
  OracleProgram.bind (monitor (prepare p tr) (fun l x => (l,x))) fun z =>
    let a := z.2.1
    let s := z.2.2
    let b := if mode a s then 18 else 17
    OracleProgram.bind (find b s (min (limit z.1) (2^64)) 0) (finish (pick a s))

theorem selected (limit : Trace → ℕ) (w : World) :
    let a := answer p w
    let s := (seedPhase (tr a) w).run.1
    let b := if mode a s then 18 else 17
    (run (audit p tr mode pick limit) (shared w)).run.1 =
      (run (finish (pick a s) (answer (find b s (attempts p tr limit w) 0) w)) (shared w)).run.1 := by
  have h := WhirSeededNonce.prepared p tr w
  unfold answer at h
  simp only [audit,OracleProgram.run_bind,ObservationReplay.run_bind,monitored,h]
  rfl

theorem exact (limit : Trace → ℕ) :
    event (audit p tr mode pick limit) bad = failed p tr mode pick (attempts p tr limit) := by
  ext w
  let a := answer p w
  let s := (seedPhase (tr a) w).run.1
  let b := if mode a s then 18 else 17
  have eq := selected p tr mode pick limit w
  dsimp only at eq
  unfold event
  simp only [Set.mem_ofPred_eq,eq]
  change w ∈ event (finish (pick a s) (answer (find b s (attempts p tr limit w) 0) w)) bad ↔
    ∃ n : Nonce, (answer (mine b (tr a) (attempts p tr limit w)) w).2 = some n ∧
      ∃ m, ¬ ((pick a s n.val).withMode m).Certified w
  rw [final_event,WhirGroundQueries.answer_eq]

def whole := audit p tr mode pick (fun _ => 2^64)

theorem full : event (whole p tr mode pick) bad = WhirSeededNonce.uncertified p tr mode pick := by
  rw [whole,exact,← WhirMinedCase.full]
  apply congrArg (failed p tr mode pick)
  funext w
  exact min_self _

theorem covers (fuel : World → ℕ) : failed p tr mode pick fuel ⊆ event (whole p tr mode pick) bad := by
  rw [full]
  exact WhirMinedCase.subset _ _ _ _ _

theorem mass (limit : Trace → ℕ) (μ : Measure World) :
    μ (failed p tr mode pick (attempts p tr limit)) =
      ∑ l ∈ WhirAcceptTransfer.flagged (audit p tr mode pick limit) bad,
        μ (WhirExtractionReplay.cell l) := by
  rw [← exact,WhirAcceptTransfer.mass]

theorem prefix_bound (limit : Trace → ℕ) (μ : Measure World) [IsProbabilityMeasure μ] :
    let ideal := WhirAdaptiveNonce.lower (prepare p tr) (setup mode pick) limit
    μ (failed p tr mode pick (attempts p tr limit)) ≤
      ideal + WhirByteTransfer.loss μ (accepted (audit p tr mode pick limit)) ideal := by
  intro ideal
  rw [← exact]
  apply WhirAcceptTransfer.bytes
  apply le_of_eq
  rw [exact,WhirMinedCase.prefix_exact]

theorem lifetime (fuel : World → ℕ) (μ : Measure World) [IsProbabilityMeasure μ]
    (cap : ENNReal) (ideal : law (failed p tr mode pick (fun _ => 2^64)) ≤ cap) :
    μ (failed p tr mode pick fuel) ≤
      cap + WhirByteTransfer.loss μ (accepted (whole p tr mode pick)) cap := by
  refine (measure_mono (covers p tr mode pick fuel)).trans
    (WhirAcceptTransfer.bytes _ _ μ cap ?_)
  rw [full,← WhirMinedCase.full]
  exact ideal

end
end FormalProof4FHE.HasteBoots.WhirMinerAudit

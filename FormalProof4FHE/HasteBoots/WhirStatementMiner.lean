module
public import FormalProof4FHE.HasteBoots.WhirStatement
public import FormalProof4FHE.HasteBoots.WhirPathFactor

@[expose] public section
/-! Soundness of the registered circuit relation under a change of
response law. Only the column-checked verifier enters the comparison. -/
namespace FormalProof4FHE.HasteBoots.WhirStatementMiner
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirLogSelection (Case)
open WhirJointQueries (Seed Nonce seedPhase)
open WhirGroundQueries (answer find mine)
open WhirSeededNonce (prepare)
open WhirForkExecution (Check)
open WhirMinedCase (failed returned)
open WhirAcceptTransfer (event accepted)
open WhirStatement (holds violation verifier)
open WhirPowRetries (cycle)
open WhirNonceSelector (selected)
open scoped Classical
noncomputable section

abbrev Result := Σ c : Case, WhirAuxFork.Parent × WhirForkVerifier.Output c.k

def falseClaim (x : Result) := ¬ holds x.1 x.2.1 x.2.2

def check (c : Case) : Check Result :=
  OracleProgram.bind (verifier c) fun out =>
    .pure (out.map fun v => ⟨c,v.1,v.2.2⟩)

theorem checked (c : Case) (w : World) :
    w ∈ event (check c) falseClaim ↔ w ∈ violation c := by
  simp only [event,check,violation,Set.mem_ofPred_eq,OracleProgram.run_bind,
    ObservationReplay.run_bind]
  cases (run (verifier c) (shared w)).run.1 with
  | none => simp [run]
  | some v =>
    obtain ⟨a,p,o⟩ := v
    change (∃ x : Result, some (⟨c,a,o⟩ : Result) = some x ∧ falseClaim x) ↔ _
    rw [show (∃ x : Result, some (⟨c,a,o⟩ : Result) = some x ∧ falseClaim x) ↔ ¬ holds c a o from
      ⟨by rintro ⟨x,h,f⟩; cases Option.some.inj h; exact f,fun h => ⟨_,rfl,h⟩⟩]
    simp

def finish (f : ℕ → Case) : Option Nonce → Check Result
  | none => .pure none
  | some n => check (f n.val)

theorem final_event (f : ℕ → Case) (out : Option Nonce) (w : World) :
    w ∈ event (finish f out) falseClaim ↔
      ∃ n : Nonce, out = some n ∧ w ∈ violation (f n.val) := by
  cases out with
  | none => simp [finish,event,run]
  | some n => simp [finish,checked]

variable {A : Type} (p : Program A) (tr : A → Transcript)
    (mode : A → Seed → Bool) (pick : A → Seed → ℕ → Case)

def audit (q : ℕ) : Check Result :=
  OracleProgram.bind (prepare p tr) fun x =>
    OracleProgram.bind (find (if mode x.1 x.2 then 18 else 17) x.2 q 0)
      (finish (pick x.1 x.2))

def unsound (fuel : World → ℕ) : Set World := {w |
  let a := answer p w
  let s := (seedPhase (tr a) w).run.1
  let b := if mode a s then 18 else 17
  ∃ n : Nonce, (answer (mine b (tr a) (fuel w)) w).2 = some n ∧
    w ∈ violation (pick a s n.val)}

theorem exact (q : ℕ) :
    event (audit p tr mode pick q) falseClaim = unsound p tr mode pick (fun _ => q) := by
  ext w
  let a := answer p w
  let s := (seedPhase (tr a) w).run.1
  let b := if mode a s then 18 else 17
  have h := WhirSeededNonce.prepared p tr w
  unfold answer at h
  simp only [event,Set.mem_ofPred_eq,audit,OracleProgram.run_bind,ObservationReplay.run_bind,h]
  change w ∈ event (finish (pick a s) (answer (find b s q 0) w)) falseClaim ↔
    ∃ n : Nonce, (answer (mine b (tr a) q) w).2 = some n ∧ w ∈ violation (pick a s n.val)
  rw [final_event,WhirGroundQueries.answer_eq]

theorem subset (fuel : World → ℕ) :
    unsound p tr mode pick fuel ⊆ failed p tr mode pick fuel := by
  rintro w ⟨n,h,v⟩
  exact ⟨n,h,(WhirCertificateEvent.wrappers _ _).mpr (WhirStatement.subset _ v)⟩

theorem covers (fuel : World → ℕ) :
    unsound p tr mode pick fuel ⊆ event (audit p tr mode pick (2^64)) falseClaim := by
  rw [exact]
  intro w
  let a := answer p w
  let s := (seedPhase (tr a) w).run.1
  let b := if mode a s then 18 else 17
  rintro ⟨n,h,v⟩
  change (answer (mine b (tr a) (fuel w)) w).2 = some n at h
  rw [WhirGroundQueries.answer_eq] at h
  let c := pick a s n.val
  have out := (returned b s (pick a s) (fuel w) w c).mpr ⟨n,h,rfl⟩
  obtain ⟨i,_,eq,first⟩ := (selected b (cycle s) (pick a s) _ w c).mp out
  have win := (selected b (cycle s) (pick a s) (2^64) w c).mpr
    ⟨i,WhirNonceSelector.early _ _ (WhirNonceSelector.wrap s) first,eq,first⟩
  obtain ⟨m,found,e⟩ := (returned b s (pick a s) _ w c).mp win
  refine ⟨m,?_,e.symm ▸ (show w ∈ violation c from v)⟩
  change (answer (mine b (tr a) (2^64)) w).2 = some m
  rw [WhirGroundQueries.answer_eq]
  exact found

def bound (v : Check Result) (μ : Measure World) (ρ cap : ENNReal) :=
  min (cap + WhirByteTransfer.loss μ (accepted v) cap)
    (ρ * cap + min (WhirAcceptTransfer.excess v μ ρ) (μ (WhirPathFactor.heavy μ v ρ)))

theorem ideal_bound (v : Check Result) (cap : ENNReal) : bound v law 1 cap = cap := by
  simp [bound,WhirByteTransfer.ideal,WhirPathFactor.empty]

theorem compare (v : Check Result) (μ : Measure World) [IsProbabilityMeasure μ]
    (ρ cap : ENNReal) (ideal : law (event v falseClaim) ≤ cap) :
    μ (event v falseClaim) ≤ bound v μ ρ cap := by
  refine le_min (WhirAcceptTransfer.bytes _ _ μ cap ideal) ?_
  rcases le_total (WhirAcceptTransfer.excess v μ ρ) (μ (WhirPathFactor.heavy μ v ρ)) with h|h
  · rw [min_eq_left h]
    exact WhirAcceptTransfer.transfer _ _ μ ρ cap ideal
  · rw [min_eq_right h]
    exact WhirPathFactor.transfer μ _ _ ρ cap ideal

theorem fixed (q : ℕ) (μ : Measure World) [IsProbabilityMeasure μ]
    (ρ cap : ENNReal) (ideal : law (failed p tr mode pick (fun _ => q)) ≤ cap) :
    μ (unsound p tr mode pick (fun _ => q)) ≤ bound (audit p tr mode pick q) μ ρ cap := by
  rw [← exact]
  apply compare
  rw [exact]
  exact (measure_mono (subset _ _ _ _ _)).trans ideal

theorem lifetime (fuel : World → ℕ) (μ : Measure World) [IsProbabilityMeasure μ]
    (ρ cap : ENNReal) (ideal : law (failed p tr mode pick (fun _ => 2^64)) ≤ cap) :
    μ (unsound p tr mode pick fuel) ≤ bound (audit p tr mode pick (2^64)) μ ρ cap := by
  have h := covers p tr mode pick fuel
  rw [exact] at h
  exact (measure_mono h).trans (fixed _ _ _ _ _ μ ρ cap ideal)

open WhirIndexMiner (select slots)
open WhirScaledPool (eligible)

theorem machine {S B : Type} (step : S → OracleMachine.Command S B) (start : S)
    (n q : ℕ) (hard : Bool) (transcript : S ⊕ B → Transcript)
    (difficulty : S ⊕ B → Seed → Bool)
    (cases : ℕ → Fin (slots n q hard) → {c : Case // eligible q hard c})
    (route : S ⊕ B → Seed → ℕ → Fin (slots n q hard)) (limit : World → ℕ)
    (μ : Measure World) [IsProbabilityMeasure μ] (ρ : ENNReal) :
    let prep := OracleMachine.take step n start
    let f := select (fun i j => (cases i j).val) route
    μ (unsound prep transcript difficulty f limit) ≤
      bound (audit prep transcript difficulty f (2^64)) μ ρ (1 / 2^80) :=
  lifetime _ _ _ _ limit μ ρ _ (WhirIndexMiner.machine step start n q hard
    transcript difficulty cases route _)

theorem machine_ideal {S B : Type} (step : S → OracleMachine.Command S B) (start : S)
    (n q : ℕ) (hard : Bool) (transcript : S ⊕ B → Transcript)
    (difficulty : S ⊕ B → Seed → Bool)
    (cases : ℕ → Fin (slots n q hard) → {c : Case // eligible q hard c})
    (route : S ⊕ B → Seed → ℕ → Fin (slots n q hard)) (limit : World → ℕ) :
    law (unsound (OracleMachine.take step n start) transcript difficulty
      (select (fun i j => (cases i j).val) route) limit) ≤ 1 / 2^80 := by
  have h := machine step start n q hard transcript difficulty cases route limit law 1
  dsimp only at h
  rw [ideal_bound] at h
  exact h

end
end FormalProof4FHE.HasteBoots.WhirStatementMiner

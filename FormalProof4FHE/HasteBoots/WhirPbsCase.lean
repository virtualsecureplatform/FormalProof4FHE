module
public import FormalProof4FHE.HasteBoots.WhirPbsPlacement

@[expose] public section
/-! Compile before running the verifier. The false-acceptance event only
mentions the public result and acceptance, with no registration premise. -/
namespace FormalProof4FHE.HasteBoots.WhirPbsCase
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirPbsRelation (Claim result Registered circuit)
open WhirPbsPlacement (Fits Available package package_registered)
open WhirPbsCompiler (Layout compile)
open WhirLogSelection (Case)
open WhirRootRegistration (root packets)
open WhirAuxFork (Parent)
open NativeRootMessage (Digest)
open WhirSharedMachine (shared)
open WhirJointQueries (Seed Nonce seedPhase)
open WhirGroundQueries (answer mine)
open WhirStatementMiner (audit bound ideal_bound)
open WhirIndexMiner (select slots)
open WhirScaledPool (eligible)
noncomputable section

structure Request where
  base : Case
  claim : Claim
  layout : Digest → Layout base.m claim.n
  room : ∀ d, Fits (base.reg.template d) claim (layout d)
  free : ∀ d, Available (base.reg.template d).job (compile claim (layout d))

variable (r : Request)

def build : Case :=
  { r.base with reg :=
    ⟨fun d => package (r.base.reg.template d) r.claim (r.layout d) (r.room d),
      r.base.reg.left,r.base.reg.right⟩ }

theorem registered (a : Parent) : Registered (circuit (build r) a) r.claim :=
  package_registered (packets r.base.reg a) r.claim (r.layout (root a))
    (r.room (root a)) (r.free (root a))

theorem output {a : Parent} {o : WhirForkVerifier.Output (build r).k}
    (h : WhirStatement.holds (build r) a o) : r.claim.output = result r.claim :=
  WhirPbsRelation.output (registered r a) h

def wrong : Set World := {w | r.claim.output ≠ result r.claim ∧
  (OracleProgram.run (WhirStatement.verifier (build r)) (shared w)).run.1 ≠ none}

theorem subset : wrong r ⊆ WhirStatement.violation (build r) := by
  rintro w ⟨bad,accept⟩
  obtain ⟨⟨a,p,o⟩,yes⟩ := Option.ne_none_iff_exists'.mp accept
  exact ⟨a,p,o,yes,fun h => bad (output r h)⟩

theorem risk : law (wrong r) ≤ 1 / 2^80 :=
  (measure_mono (subset r)).trans (WhirStatement.risk (build r))

def mined {A : Type} (p : OracleProgram.Program A) (tr : A → Transcript)
    (mode : A → Seed → Bool) (pick : A → Seed → ℕ → Request) (fuel : World → ℕ) :
    Set World := {w |
  let a := answer p w
  let s := (seedPhase (tr a) w).run.1
  let b := if mode a s then 18 else 17
  ∃ n : Nonce, (answer (mine b (tr a) (fuel w)) w).2 = some n ∧
    w ∈ wrong (pick a s n.val)}

variable {S B : Type} (step : S → OracleMachine.Command S B) (start : S)
    (n q : ℕ) (hard : Bool) (transcript : S ⊕ B → Transcript)
    (difficulty : S ⊕ B → Seed → Bool)
    (cases : ℕ → Fin (slots n q hard) → {v : Request // eligible q hard v.base})
    (route : S ⊕ B → Seed → ℕ → Fin (slots n q hard)) (limit : World → ℕ)

theorem machine (μ : Measure World) [IsProbabilityMeasure μ] (ρ : ENNReal) :
    let prep := OracleMachine.take step n start
    let f := select (fun i j => build (cases i j).val) route
    μ (mined prep transcript difficulty (fun a s i => (cases i (route a s i)).val) limit) ≤
      bound (audit prep transcript difficulty f (2^64)) μ ρ (1 / 2^80) := by
  refine le_trans (measure_mono ?_) (WhirStatementMiner.machine step start n q hard
    transcript difficulty (fun i j => ⟨build (cases i j).val,(cases i j).property⟩)
    route limit μ ρ)
  rintro w ⟨nonce,found,bad⟩
  exact ⟨nonce,found,subset _ bad⟩

theorem machine_ideal :
    law (mined (OracleMachine.take step n start) transcript difficulty
      (fun a s i => (cases i (route a s i)).val) limit) ≤ 1 / 2^80 := by
  have h := machine step start n q hard transcript difficulty cases route limit law 1
  dsimp only at h
  rw [ideal_bound] at h
  exact h

end
end FormalProof4FHE.HasteBoots.WhirPbsCase

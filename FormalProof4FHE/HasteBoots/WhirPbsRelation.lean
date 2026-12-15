module
public import FormalProof4FHE.HasteBoots.WhirPbsRotation

@[expose] public section
/-! An application statement about the equations actually selected by the
accepted parent. Registration is a syntactic condition on the public rows.
The semantic implication uses no distributional assumptions. -/
namespace FormalProof4FHE.HasteBoots.WhirPbsRelation
open NativeFields (goldilocksModulus)
open WhirGateLayout (Circuit)
open WhirPbsRows (Ciphertext Switch switched)
open WhirPbsRotation (Chain initial bias chain read_initial read_bias)
open WhirRadixRows (Valid)
open WhirAuxFork (Parent)
open WhirStatementMiner (audit bound ideal_bound)
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirLogSelection (Case)
open WhirJointQueries (Seed Nonce seedPhase)
open WhirGroundQueries (answer mine)
open WhirStatement (holds violation verifier)
noncomputable section

structure Claim where
  n : ℕ
  nz : NeZero n
  d : ℕ
  shape : d ≤ n
  brLevels : ℕ
  ksLevels : ℕ
  brBits : ℕ
  ksBits : ℕ
  stride : ℕ
  key : NativePBS.PublicKey goldilocksModulus n d brLevels ksLevels
  input : NativePBS.Inputs goldilocksModulus d
  output : Ciphertext d

def result (x : Claim) :=
  let _ := x.nz
  CanonicalPBS.evaluate x.brBits x.ksBits x.stride x.shape x.key x.input

open NativeBlindRotation (Controls)

def schedule {n l : ℕ} (skipZero : Bool) (keys : Controls goldilocksModulus n l) :=
  if skipZero then keys.filter (fun k => k.2 != 0) else keys

theorem schedule_run {n l : ℕ} (skipZero : Bool) (bits : ℕ)
    (keys : Controls goldilocksModulus n l) (acc : WhirPbsRows.Acc n) :
    NativeBlindRotation.run bits (schedule skipZero keys) acc =
      NativeBlindRotation.run bits keys acc := by
  cases skipZero with
  | false => rfl
  | true =>
    induction keys generalizing acc with
    | nil => rfl
    | cons head tail ih =>
      obtain ⟨key,e⟩ := head
      by_cases h : e = 0
      · subst e
        simp [schedule,NativeBlindRotation.run,NativeBlindRotation.step_zero] at ih ⊢
        exact ih acc
      · simp [schedule,h,NativeBlindRotation.run] at ih ⊢
        exact ih _

def Registered {r m k : ℕ} (c : Circuit r m k) (x : Claim) : Prop :=
  let _ := x.nz
  let front := NativePublic.frontend (n := x.n) x.stride x.input.1 x.input.2
  ∃ skipZero path last src,
    Chain c x.brBits (schedule skipZero (NativePBS.controls x.key front))
      (initial (NativePBS.initial front)) path last ∧
    Switch c x.ksBits x.key.switching x.shape (bias last) x.output src

theorem correct {r m k : ℕ} {c : Circuit r m k} {a g : WhirOtp.Memory} {x : Claim}
    (ok : Valid c a g) (reg : Registered c x) : x.output = result x := by
  let _ := x.nz
  obtain ⟨skipZero,path,last,src,steps,finish⟩ := reg
  have read := chain ok (read_initial _) steps
  rw [schedule_run] at read
  exact switched ok (read_bias read) finish

def circuit (c : Case) (a : Parent) :=
  let _ := c.nz
  let st := WhirStageReader.stages c.l c.z (WhirRootRegistration.packets c.reg)
  WhirMultiplicity.circuit
    (WhirGkrCircuit.registered (WhirTerminalMachine.design (WhirLiftTerminal.jobs st)) a)

theorem output {c : Case} {a : Parent} {o : WhirForkVerifier.Output c.k} {x : Claim}
    (reg : Registered (circuit c a) x) (h : holds c a o) : x.output = result x := by
  obtain ⟨base,_,zero,gates,_⟩ := h
  exact correct (a := base 0) (g := base 3) ⟨zero,gates⟩ reg

theorem relation {c : Case} {a : Parent} {o : WhirForkVerifier.Output c.k} {x : Claim}
    (reg : Registered (circuit c a) x) (h : holds c a o) :
    let _ := x.nz
    CanonicalPBS.Relation x.brBits x.ksBits x.stride x.shape x.key x.input x.output
      (CanonicalPBS.makeTrace x.brBits x.ksBits x.stride x.key x.input) := by
  let _ := x.nz
  rw [output reg h]
  exact CanonicalPBS.makeTrace_valid _ _ _ _ _ _

/-- Quantify over all claims, even ones selected after seeing the parent. -/
def inconsistent (c : Case) : Set World := {w | ∃ a p o,
  (run (verifier c) (shared w)).run.1 = some (a,p,o) ∧
    ∃ x : Claim, Registered (circuit c a) x ∧ x.output ≠ result x}

theorem subset (c : Case) : inconsistent c ⊆ violation c := by
  rintro w ⟨a,p,o,yes,x,reg,bad⟩
  exact ⟨a,p,o,yes,fun h => bad (output reg h)⟩

theorem risk (c : Case) : law (inconsistent c) ≤ 1 / 2^80 :=
  (measure_mono (subset c)).trans (WhirStatement.risk c)

variable {A : Type} (p : Program A) (tr : A → Transcript)
    (mode : A → Seed → Bool) (pick : A → Seed → ℕ → Case)

def unsound (fuel : World → ℕ) : Set World := {w |
  let a := answer p w
  let s := (seedPhase (tr a) w).run.1
  let b := if mode a s then 18 else 17
  ∃ n : Nonce, (answer (mine b (tr a) (fuel w)) w).2 = some n ∧
    w ∈ inconsistent (pick a s n.val)}

theorem covers (fuel : World → ℕ) :
    unsound p tr mode pick fuel ⊆ WhirStatementMiner.unsound p tr mode pick fuel := by
  rintro w ⟨n,found,bad⟩
  exact ⟨n,found,subset _ bad⟩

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
  (measure_mono (covers _ _ _ _ _)).trans
    (WhirStatementMiner.machine step start n q hard transcript difficulty cases route limit μ ρ)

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
end FormalProof4FHE.HasteBoots.WhirPbsRelation

module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsMachineSecurity
@[expose] public section

/-! A service call sends bytes from tape zero to a separate verifier. The
attacker receives one response bit and may branch on it in the next tick.
Setup and verification read the same ideal world as ordinary attacker ticks.
Only the attacker's installation, ticks and request transmission are charged. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle parameters)
open ConstructedGoldClassicalStandardEntry (Context program)
open ConstructedGoldPbsExperiment (Reference Accepted publicFields claimedInput claimedOutput)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open InputIndexedOracle (Input World law)
open NativeTranscript (Observation)
open PrivateCoinByteMachine (State Instruction initialise tick)
open PrivateCoinReplay (Tape)
open OracleProgram (Program run)
open MeasureTheory
noncomputable section

structure Deployment (M : Type) where
  publicData : Input
  stride : ℕ
  key : NativePBS.PublicKey NativeFields.goldilocksModulus 1024 728 8 13
  decode : Input → Option (Context M × M)

def reference {M : Type} (d : Deployment M) (ctx : Context M) : Reference :=
  ⟨d.stride,d.key,claimedInput ctx.statement⟩

/-- At service addresses the machine sends tape zero and receives the decision
in register zero. Other addresses retain the existing instruction semantics. -/
structure Machine where
  code : List Instruction
  privateData : ClosedByteMachine.Tape → Input
  service : Finset ℕ

def calls (a : Machine) (s : State) : Bool :=
  s.machine.stopped.isNone && decide (s.machine.pc < a.code.length) && decide (s.machine.pc ∈ a.service)

def passes {M : Type} (bundle : Bundle) (ctx : Context M) (mem : M) (world : World) : Prop :=
  ctx.bundle = bundle ∧ ctx.repetitions.val = 1 ∧ ctx.switchingRepetitions.val = 1 ∧ Accepted ctx mem world

def response {M : Type} (bundle : Bundle) (d : Deployment M) (bytes : Input) (world : World) : Bool := by
  classical
  exact match d.decode bytes with
    | none => false
    | some (ctx,mem) => decide (passes bundle ctx mem world)

def advance {M : Type} (bundle : Bundle) (d : Deployment M) (a : Machine) (e : Tape × World) (s : State) : State :=
  if calls a s then
    let bytes := s.machine.tapes 0
    let answer := response bundle d bytes e.2
    ⟨ClosedByteMachine.setRegister (ClosedByteMachine.charge s.machine (1 + bytes.length)) 0 (if answer then 1 else 0),s.cursor⟩
  else (run (tick a.code d.publicData e.1 s) e.2).run.1

def state {M : Type} (bundle : Bundle) (d : Deployment M) (a : Machine) (e : Tape × World) : ℕ → State
  | 0 => initialise a.code a.privateData
  | n+1 => advance bundle d a e (state bundle d a e n)

def attempts {M : Type} (bundle : Bundle) (d : Deployment M) (a : Machine) (e : Tape × World) : ℕ → ℕ
  | 0 => 0
  | n+1 => attempts bundle d a e n + if calls a (state bundle d a e n) then 1 else 0

theorem attempts_le_work {M : Type} (bundle : Bundle) (d : Deployment M) (a : Machine) (e : Tape × World) (n : ℕ) :
    (initialise a.code a.privateData).work + attempts bundle d a e n ≤ (state bundle d a e n).work := by
  induction n with
  | zero => simp [state,attempts]
  | succ n ih =>
    let s := state bundle d a e n
    change _ + (_ + if calls a s then 1 else 0) ≤ (advance bundle d a e s).work
    change _ + _ ≤ s.work at ih
    unfold advance
    split
    · simp_all [State.work,ClosedByteMachine.setRegister,ClosedByteMachine.charge]
      omega
    · rw [PrivateCoinByteMachine.tick_work_eq]
      simp_all
      omega

def badAt {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine) (e : Tape × World) (n : ℕ) : Prop :=
  let d := (run setup e.2).run.1
  let s := state bundle d a e n
  calls a s = true ∧ ∃ ctx mem, d.decode (s.machine.tapes 0) = some (ctx,mem) ∧
    passes bundle ctx mem e.2 ∧ claimedOutput ctx.statement ≠ (reference d ctx).output

/-- Honest preprocessing binds every decoded request to the public reference.
This is an obligation on the trusted setup/decoder pair, separate from acceptance. -/
def Authenticated {M : Type} (setup : Program (Deployment M)) : Prop :=
  ∀ world bytes ctx mem, let d := (run setup world).run.1
    d.decode bytes = some (ctx,mem) →
      IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)) ∧
      ConstructedGoldPbsSetup.SetupDecoding (parameters ctx.bundle .finalCoefficients)
        (nttRoot ctx.runtime.tables) world (run setup world).run.2 (publicFields ctx) (reference d ctx) ∧
      ConstructedGoldPbsBlindSetup.blindCommitted (parameters ctx.bundle .coefficients)
        (nttRoot ctx.runtime.tables) world (run setup world).run.2 ctx.binary.roots.val d.key

/-- Replay by a comparison byte machine. Each setup observation and the ordered
verification log must be present at one finite horizon of that machine. -/
def Replay {M : Type} (setup : Program (Deployment M)) (comparison : ConstructedGoldPbsMachineHistory.Adversary M)
    (e : Tape × World) (ctx : Context M) (mem : M) : Prop :=
  ∃ fuel, let log := (ConstructedGoldPbsMachineHistory.result comparison fuel e).2
    (run setup e.2).run.2 ⊆ log ∧ (run (program ctx mem) e.2).run.2.Sublist log

def uncoveredAt {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine)
    (comparison : ConstructedGoldPbsMachineHistory.Adversary M) (e : Tape × World) (n : ℕ) : Prop :=
  let d := (run setup e.2).run.1
  let s := state bundle d a e n
  badAt bundle setup a e n ∧ ∃ ctx mem, d.decode (s.machine.tapes 0) = some (ctx,mem) ∧ ¬Replay setup comparison e ctx mem

theorem split {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine)
    (comparison : ConstructedGoldPbsMachineHistory.Adversary M) (auth : Authenticated setup) (e : Tape × World) (n : ℕ)
    (bad : badAt bundle setup a e n) :
    ConstructedGoldPbsForged.ForgedWithin (some (2^14)) M bundle comparison.code comparison.publicData comparison.privateData e ∨
    uncoveredAt bundle setup a comparison e n := by
  have original := bad
  obtain ⟨_,ctx,mem,decoded,⟨calibrated,br,ks,accepted⟩,wrong⟩ := bad
  by_cases covered : Replay setup comparison e ctx mem
  · obtain ⟨fuel,included,observed⟩ := covered
    obtain ⟨primitive,switched,blind⟩ := auth e.2 _ ctx mem decoded
    exact Or.inl ⟨fuel,⟨ctx,calibrated,mem,accepted,observed⟩,_,⟨⟨primitive,
      ConstructedGoldPbsForged.setupDecoding_mono _ _ _ _ _ included _ _ switched,wrong⟩,by change ctx.switchingRepetitions.val ≤ 2^14; omega,
      ConstructedGoldPbsForged.blindCommitted_mono _ _ _ _ _ included _ _ blind⟩,by change ctx.repetitions.val ≤ 2^14; omega⟩
  · exact Or.inr ⟨original,ctx,mem,decoded,covered⟩

theorem external_risk {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine)
    (comparison : ConstructedGoldPbsMachineHistory.Adversary M) (auth : Authenticated setup) :
    let μ := comparison.coins.prod law
    (2 : ENNReal)^128 * μ {e | ∃ n, badAt bundle setup a e n} ≤
      (171/1024 + 300/1024 : ENNReal) *
        PrivateCoinByteWork.expectedWork comparison.coins comparison.code comparison.publicData comparison.privateData +
        (2 : ENNReal)^128 * μ {e | ∃ n, uncoveredAt bundle setup a comparison e n} := by
  intro μ
  have incl : {e | ∃ n, badAt bundle setup a e n} ⊆
      {e | ConstructedGoldPbsForged.ForgedWithin (some (2^14)) M bundle comparison.code comparison.publicData comparison.privateData e} ∪
      {e | ∃ n, uncoveredAt bundle setup a comparison e n} := by
    rintro e ⟨n,bad⟩
    exact (split bundle setup a comparison auth e n bad).imp_right (fun h => ⟨n,h⟩)
  apply (mul_le_mul_of_nonneg_left ((measure_mono incl).trans (measure_union_le _ _)) (by positivity)).trans
  rw [mul_add]
  exact add_le_add (ConstructedGoldPbsCalibratedSoundness.forged_work_fraction _ _ _ _ _ _) le_rfl

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier

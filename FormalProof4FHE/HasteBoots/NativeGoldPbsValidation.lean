module
public import FormalProof4FHE.HasteBoots.NativeGoldPbsParameters
@[expose] public section

/-! The Brakedown branch of canonical PBS parameter/setup validation, retaining
the native order of geometry checks and context calls. Checked totalizations
of native-size operations expose failures; they do not cap analysis loops.
Brakedown exposes no finite opening limit, but the native schedule arithmetic
is still evaluated. Config construction and the outer dispatcher are separate. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPbsValidation
open NativeGoldPbsSetupWire (Config Setup)
open NativeGoldPbsParameters (Roles publicKey)
open NativeBrakedownContext (Parameters)
open NativeGoldBlockCode (Stored)
open NativeUsizeMessage (Usize)
open OracleProgram (Program bind run)
open InputIndexedOracle (World)

def checked (value : ℕ) : Option Usize := if fits : value < 2^64 then some ⟨value,fits⟩ else none
def power (value : ℕ) : Bool := decide (value ≠ 0 ∧ 2^value.log2 = value)
def padded (rounds : Usize) : ℕ := 2^(NativeGoldBlockCode.nextLog rounds.val)

def dimensions (config : Config) (width : Usize) : Option (Fin 4 → Usize) := do
  if !power width.val || config.n.val < width.val then none else do
    let twice ← checked (2*config.n.val)
    let _ ← checked (padded config.lwe)
    let short ← checked ((twice.val/width.val).log2)
    let source ← checked (short.val+(padded config.lwe).log2)
    let helper ← checked (source.val+width.val.log2)
    let finalHelper ← checked (short.val+width.val.log2)
    pure ![source,helper,short,finalHelper]

def decomposition (config : Config) : Option (Usize × Usize) := do
  let _ ← checked (padded config.lwe)
  let length ← checked (config.n.val*padded config.lwe*2)
  let digits ← NativeGoldPbsDigits.count config.brBits length config.repetitions
  pure (length,digits)

def checkTasks : List (Parameters Stored × (Unit → Bool)) → Program Bool
  | [] => .pure true
  | task :: rest => if task.2 () then
      bind (NativeBrakedownContext.context NativeGoldBlockCode.description.row task.1) (fun digest =>
        match digest with | none => .pure false | some _ => checkTasks rest)
    else .pure false

def sourceTasks (width vars : Usize) (parameters : List (Parameters Stored)) : List (Parameters Stored × (Unit → Bool)) :=
  parameters.map (fun parameter => (parameter,fun _ => decide (parameter.width = width ∧ parameter.numVariables = vars)))

def helperTask (width vars : Usize) (parameter : Parameters Stored) : Parameters Stored × (Unit → Bool) :=
  (parameter,fun _ => decide ((parameter.width = width ∨ parameter.width.val = 3) ∧ parameter.numVariables = vars))

def canonicalSetup (pp : Roles) (setup : Setup) : Program Bool :=
  match dimensions setup.config (pp 2).width with
  | none => .pure false
  | some dims =>
      let tasks := (List.ofFn (fun index : Fin 4 =>
        let parameter := (![pp 2,pp 5,pp 13,pp 16] : Fin 4 → Parameters Stored) index
        (parameter,fun _ => (if index.val%2 = 0 then decide (parameter.width = (pp 2).width)
          else decide (0 < parameter.width.val ∧ parameter.width.val ≤ (pp 2).width.val)) &&
          decide (parameter.numVariables = dims index))))
      bind (checkTasks tasks) (fun valid => if valid then
        bind (publicKey (pp 2) setup.br.context setup.br.roots) (fun binary => match binary with
          | none => .pure false
          | some _ => bind (publicKey (pp 13) setup.ks.context setup.ks.roots) (fun switching => .pure switching.isSome))
        else .pure false)

def allowances (config : Config) (width : Usize) : Option (Fin 17 → Usize) := do
  let _ ← dimensions config width
  if !power config.n.val || config.lwe.val = 0 then none else do
    let rounds ← checked (padded config.lwe)
    let _ ← checked (config.n.val*rounds.val*2)
    if !power width.val || config.n.val < width.val then none else do
      let coefficients ← checked (width.val+2)
      let evaluations ← checked (width.val+1)
      let inputs ← checked (1+1)
      let accumulatorInput ← checked (rounds.val.log2+3+width.val)
      let monomialProduct ← checked (1+width.val)
      pure ![coefficients,evaluations,1,inputs,3,2,accumulatorInput,monomialProduct,3,2,evaluations,
        coefficients,evaluations,1,2,3,2]

def budget (config : Config) (width : Usize) : Bool := (allowances config width).isSome

def validate (pp : Roles) (setup : Setup) : Program Bool :=
  match dimensions setup.config (pp 0).width with
  | none => .pure false
  | some dims => if (pp 0).width.val < 3 then .pure false else
      bind (checkTasks (sourceTasks (pp 0).width (dims 0) (NativeGoldPbsParameters.main pp))) (fun main =>
        if !main then .pure false else
        bind (checkTasks [helperTask (pp 0).width (dims 1) (pp 5),helperTask (pp 0).width (dims 3) (pp 16)]) (fun helpers =>
          if !helpers then .pure false else
          match decomposition setup.config with
          | none => .pure false
          | some (_,digits) => if setup.br.roots.val.length ≠ 2*digits.val ∨ setup.br.polynomialSize ≠ setup.config.n ∨
              setup.br.rounds ≠ setup.config.lwe ∨ setup.br.basisBits ≠ setup.config.brBits then .pure false else
            bind (checkTasks (sourceTasks (pp 0).width (dims 2) (NativeGoldPbsParameters.finalSources pp))) (fun finalValid =>
              if !finalValid then .pure false else
              bind (canonicalSetup pp setup) (fun setupValid => if setupValid then .pure (budget setup.config (pp 0).width) else .pure false))))

theorem checked_spec (value : ℕ) (word : Usize) (computed : checked value = some word) : word.val = value := by
  unfold checked at computed
  split at computed
  · cases Option.some.inj computed
    rfl
  · contradiction

theorem decomposition_spec (config : Config) (length digits : Usize)
    (computed : decomposition config = some (length,digits)) :
    length.val = config.n.val*padded config.lwe*2 ∧
      NativeGoldPbsDigits.count config.brBits length config.repetitions = some digits := by
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨actualLength,lengthAt,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨actualDigits,digitsAt,same⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj same
  exact ⟨checked_spec _ _ lengthAt,digitsAt⟩

theorem checkTasks_origin (tasks : List (Parameters Stored × (Unit → Bool))) (world : World)
    (computed : (run (checkTasks tasks) world).run.1 = true) :
    ∀ task ∈ tasks, task.2 () = true ∧ ∃ digest,
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row task.1) world).run.1 = some digest := by
  induction tasks with
  | nil => intro task member; cases member
  | cons task rest ih =>
      unfold checkTasks at computed
      split at computed
      · rename_i allowed
        simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at computed
        cases found : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row task.1) world).run.1 with
        | none => simp only [found,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
        | some digest =>
            simp only [found] at computed
            intro selected member
            rcases List.mem_cons.mp member with same | later
            · subst selected
              exact ⟨allowed,digest,found⟩
            · exact ih computed selected later
      · cases computed

/-- A context check records one SHA-512 observation for the parameter. -/
def contextObservation (world : World) (parameter : Parameters Stored) : NativeTranscript.Observation :=
  let input := NativeGoldPbsParameters.contextInput parameter
  .hash input (List.ofFn (InputIndexedOracle.sha512 world input))

/-- A successful validation task list records the contexts in task order,
including repeated visits to the same parameter. -/
theorem checkTasks_success_observations (tasks : List (Parameters Stored × (Unit → Bool)))
    (world : World) (success : (run (checkTasks tasks) world).run.1 = true) :
    (run (checkTasks tasks) world).run.2 =
      tasks.map (fun task => contextObservation world task.1) := by
  induction tasks with
  | nil => rfl
  | cons task rest ih =>
    by_cases allowed : task.2 () = true
    · simp only [checkTasks, allowed, ite_true, OracleProgram.run_bind, ObservationReplay.run_bind,
        NativeGoldPbsParameters.context_exact] at success ⊢
      rw [ih success]
      rfl
    · simp [checkTasks, allowed, run] at success

/-- Public-key validation always hashes its context once. The equality test
that follows contributes no observation even when the supplied digest differs. -/
theorem publicKey_observations (parameter : Parameters Stored)
    (expected : NativeRootMessage.Digest) (roots : NativePrefixCodec.Vector NativeRootMessage.Digest)
    (world : World) :
    (run (publicKey parameter expected roots) world).run.2 = [contextObservation world parameter] := by
  simp only [publicKey, OracleProgram.run_bind, ObservationReplay.run_bind,
    NativeGoldPbsParameters.context_exact, run, CanonicalTranscriptSampler.run_pure, List.append_nil]
  rfl

/-- Successful canonical setup validation checks four parameter contexts,
then hashes the bootstrap and switching key contexts in that order. -/
theorem canonicalSetup_success_observations (pp : Roles) (setup : Setup) (world : World)
    (success : (run (canonicalSetup pp setup) world).run.1 = true) :
    (run (canonicalSetup pp setup) world).run.2 =
      [pp 2, pp 5, pp 13, pp 16, pp 2, pp 13].map (contextObservation world) := by
  cases geometry : dimensions setup.config (pp 2).width with
  | none => simp [canonicalSetup, geometry, run] at success
  | some dims =>
    simp only [canonicalSetup, geometry] at success ⊢
    let tasks := List.ofFn (fun index : Fin 4 =>
      let parameter := (![pp 2,pp 5,pp 13,pp 16] : Fin 4 → Parameters Stored) index
      (parameter, fun _ : Unit => (if index.val%2 = 0 then decide (parameter.width = (pp 2).width)
        else decide (0 < parameter.width.val ∧ parameter.width.val ≤ (pp 2).width.val)) &&
        decide (parameter.numVariables = dims index)))
    change (run (bind (checkTasks tasks) _) world).run.1 = true at success
    change (run (bind (checkTasks tasks) _) world).run.2 = _
    simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at success ⊢
    cases valid : (run (checkTasks tasks) world).run.1 with
    | false => simp [valid, run] at success
    | true =>
      rw [checkTasks_success_observations tasks world valid]
      simp only [valid, ite_true, OracleProgram.run_bind, ObservationReplay.run_bind] at success ⊢
      cases binary : (run (publicKey (pp 2) setup.br.context setup.br.roots) world).run.1 with
      | none => simp [binary, run] at success
      | some keys =>
        simp only [OracleProgram.run_bind, ObservationReplay.run_bind,
          publicKey_observations, run, CanonicalTranscriptSampler.run_pure, List.append_nil]
        rfl

/-- Successful validation records the main, helper, final-source and
canonical-setup context hashes in verifier order. -/
theorem validate_success_observations (pp : Roles) (setup : Setup) (world : World)
    (success : (run (validate pp setup) world).run.1 = true) :
    (run (validate pp setup) world).run.2 =
      (NativeGoldPbsParameters.main pp ++ [pp 5, pp 16] ++ NativeGoldPbsParameters.finalSources pp ++
        [pp 2, pp 5, pp 13, pp 16, pp 2, pp 13]).map (contextObservation world) := by
  cases geometry : dimensions setup.config (pp 0).width with
  | none => simp [validate, geometry, run] at success
  | some dims =>
    by_cases width : (pp 0).width.val < 3
    · simp [validate, geometry, width, run] at success
    · let mainTasks := sourceTasks (pp 0).width (dims 0) (NativeGoldPbsParameters.main pp)
      let helperTasks := [helperTask (pp 0).width (dims 1) (pp 5), helperTask (pp 0).width (dims 3) (pp 16)]
      let finalTasks := sourceTasks (pp 0).width (dims 2) (NativeGoldPbsParameters.finalSources pp)
      simp only [validate, geometry, ite_eq_right width] at success ⊢
      change (run (bind (checkTasks mainTasks) _) world).run.1 = true at success
      change (run (bind (checkTasks mainTasks) _) world).run.2 = _
      simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at success ⊢
      cases main : (run (checkTasks mainTasks) world).run.1 with
      | false => simp [main, run] at success
      | true =>
        rw [checkTasks_success_observations mainTasks world main]
        simp only [main, Bool.not_true, Bool.false_eq_true, ite_false] at success ⊢
        simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at success ⊢
        cases helpers : (run (checkTasks helperTasks) world).run.1 with
        | false => simp [helperTasks, helpers, run] at success
        | true =>
          have helpersLog := checkTasks_success_observations helperTasks world helpers
          dsimp only [helperTasks] at helpers helpersLog
          rw [helpersLog]
          simp only [helpers, Bool.not_true, Bool.false_eq_true, ite_false] at success ⊢
          cases digitsAt : decomposition setup.config with
          | none => simp [digitsAt, run] at success
          | some result =>
            rcases result with ⟨length, digits⟩
            by_cases bad : setup.br.roots.val.length ≠ 2 * digits.val ∨
                setup.br.polynomialSize ≠ setup.config.n ∨ setup.br.rounds ≠ setup.config.lwe ∨
                setup.br.basisBits ≠ setup.config.brBits
            · simp [digitsAt, bad, run] at success
            · simp only [digitsAt, ite_eq_right bad, OracleProgram.run_bind, ObservationReplay.run_bind] at success ⊢
              cases final : (run (checkTasks finalTasks) world).run.1 with
              | false => simp [finalTasks, final, run] at success
              | true =>
                have finalLog := checkTasks_success_observations finalTasks world final
                dsimp only [finalTasks] at final finalLog
                rw [finalLog]
                simp only [final, Bool.not_true, Bool.false_eq_true, ite_false,
                  OracleProgram.run_bind, ObservationReplay.run_bind] at success ⊢
                cases canonical : (run (canonicalSetup pp setup) world).run.1 with
                | false => simp [canonical, run] at success
                | true =>
                  rw [canonicalSetup_success_observations pp setup world canonical]
                  simp [run, mainTasks, sourceTasks, helperTask, List.map_map, Function.comp_def, List.append_assoc]
                  rfl

theorem validate_success_observation_count (pp : Roles) (setup : Setup) (world : World)
    (success : (run (validate pp setup) world).run.1 = true) :
    (run (validate pp setup) world).run.2.length = 22 := by
  rw [validate_success_observations pp setup world success]
  rfl

theorem replay (pp : Roles) (setup : Setup) : ObservationReplay.Replayable (run (validate pp setup)) :=
  OracleProgram.run_replay _

end FormalProof4FHE.HasteBoots.NativeGoldPbsValidation

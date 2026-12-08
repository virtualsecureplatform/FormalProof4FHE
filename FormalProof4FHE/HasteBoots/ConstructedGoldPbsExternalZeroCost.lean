module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost
open NativeGoldSingleZeroVerifier
open NativeGoldPackedZeroVerifier (Request)
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeTranscript (Transcript Observation)
open NativeFields (goldilocksModulus)
open ConstructedGoldPbsExternalZeroGrowth
open ConstructedGoldPbsExternalRetryRisk (Slow attempts)
open ConstructedGoldPbsExternalVerifier (observationWork)
open InputIndexedOracle (World)
noncomputable section

private def progress (n : ℕ) (m : Machine) :=
  88 * stage n m + match m.inner.control with
    | .sampling _ s => s.phase.consumed.length / 8
    | _ => 0

private theorem field_limit (w : World) (r : Request) (s : NativeFieldVector.State) (log : List Observation)
    (source : NativeFieldCollectorLogs.Source goldilocksModulus (fieldPhase r) r.count.val s w log)
    (small : r.count.val ≤ 72) (safe : ¬Slow log w) : s.phase.consumed.length ≤ 680 := by
  obtain ⟨fuel,state,logs⟩ := source
  let phase := fieldPhase r
  let init := NativeFieldVector.initial phase r.count.val
  let out := NativeFieldVector.execute goldilocksModulus fuel init w
  have accounted := (ConstructedGoldPbsExternalSamplingCost.collection_cost goldilocksModulus fuel init w).2.1
  change out.1.phase.consumed.length = 0 + out.2.length * 8 at accounted
  change out.1 = s at state
  rw [state,zero_add] at accounted
  by_cases empty : out.2.length = 0
  · omega
  have hcount : r.count.val ≠ 0 := by
    intro h
    have noDraw := congrArg (fun res : NativeFieldVector.State × List Observation => res.2.length)
      (NativeFieldVector.execute_complete goldilocksModulus fuel init w h)
    exact empty noDraw
  cases fuel with
  | zero => exact (empty rfl).elim
  | succ fuel =>
    have first := NativePrimeReadExposure.collect_read goldilocksModulus fuel init w hcount
    have seen : CausalStreamExposure.seen log phase.pending.input = true := by
      apply List.any_eq_true.mpr
      refine ⟨_,logs.subset first,?_⟩
      simp only [CausalStreamExposure.touches,decide_eq_true_eq,InputIndexedOracle.bytes_length]
      exact ⟨rfl,by decide +kernel⟩
    have cap := (ConstructedGoldPbsExternalRetryRisk.draws_le safe phase rfl seen (fuel+1) r.count.val).1
    change out.2.length ≤ attempts r.count.val at cap
    unfold attempts at cap
    omega

private theorem request_size (shape : Shape) (proof : Instance) (t : Transcript) (w : World) (k : ℕ)
    (r : Request) (s : NativeFieldVector.State)
    (active : (execute shape proof k (initial t shape proof) w).1.inner.control = .sampling r s)
    (vars : shape.numVariables.val ≤ 19) (width : shape.width.val = 4) : r.count.val ≤ 72 := by
  cases ok : NativeGoldSingleZeroWire.begin t shape proof with
  | error reason =>
    have stop := execute_terminal shape proof k (initial t shape proof) w
      (Or.inr ⟨.invalidFirst,by simp only [initial,ok]⟩)
    rw [stop] at active
    simp only [initial,ok] at active
    cases active
  | ok pair =>
    obtain ⟨bound,info⟩ := pair
    obtain ⟨geo⟩ := NativeGoldSingleZeroProgress.begin_geometry t bound shape proof info ok
    have valid := NativeGoldSingleZeroProgress.execute_valid shape proof geo k _ w
      (NativeGoldSingleZeroProgress.initial_valid t bound shape proof info ok geo)
    rw [NativeGoldPackedZeroProgress.Valid,active] at valid
    change NativeGoldPackedZeroProgress.RequestValid geo r _ at valid
    have first : geo.first = shape := Option.some.inj geo.head.symm
    unfold NativeGoldPackedZeroProgress.RequestValid at valid
    split at valid
    · rw [valid.2.2.2.2.2,valid.2.2.2.1,valid.2.2.2.2.1,first,width]
      omega
    · rw [valid.2.2.2,valid.2.2.1,first,width]
      decide
    · rw [valid.2.2.1,valid.2.1,first,width]
      decide

private theorem ready_step (shape : Shape) (proof : Instance) (m : Machine) (w : World)
    (phase : NativeGoldPackedZeroVerifier.Ready) (h : m.inner.control = .ready phase) :
    let n := shape.numVariables.val-1
    let next := tickExecute shape proof m w
    progress n m + next.2.length ≤ progress n next.1 := by
  intro n
  simp only [tickExecute,h]
  generalize atPrep : prepare phase shape proof m = res
  cases res with
  | inl stop =>
    cases phase <;> simp only [prepare] at atPrep
    all_goals repeat' split at atPrep
    all_goals cases atPrep
    all_goals simp only [NativeGoldPackedZeroVerifier.finish]
    all_goals repeat' split
    all_goals simp [progress,stage,fail,NativeGoldPackedZeroVerifier.fail, *]
    all_goals first | omega | split <;> omega
  | inr pair =>
    cases phase <;> simp only [prepare] at atPrep
    all_goals repeat' split at atPrep
    all_goals cases atPrep
    all_goals simp [progress,stage, *,NativeFieldVector.initial,NativePrimeRequest.phase,
      NativeTranscript.beginField]
    all_goals split <;> omega

private theorem finished_step (m : Machine) (r : Request) (s : NativeFieldVector.State) (n : ℕ) (proof : Instance)
    (h : m.inner.control = .sampling r s) (live : Active n m r)
    (values : NativeFieldVector.State) (next : Transcript) (cap : s.phase.consumed.length ≤ 680) :
    progress n m+3 ≤ progress n (afterField proof m r (.finished values next)) := by
  obtain ⟨use,before,label,count⟩ := r
  cases use with
  | equality idx width vars =>
    simp only [afterField,NativeGoldPackedZeroVerifier.afterField]
    split <;> simp [progress,stage,h,NativeGoldPackedZeroVerifier.fail] <;> omega
  | first width =>
    simp only [afterField,NativeGoldPackedZeroVerifier.afterField]
    repeat' split
    all_goals simp [progress,stage,h,NativeGoldPackedZeroVerifier.fail]
    all_goals first | omega | split <;> omega
  | round width packet =>
    obtain ⟨tail,inside⟩ := live.2.2
    simp only [afterField,NativeGoldPackedZeroVerifier.afterField]
    repeat' split
    all_goals simp [progress,stage,h,NativeGoldPackedZeroVerifier.fail,tail]
    all_goals omega


private theorem sample_step (shape : Shape) (proof : Instance) (m : Machine) (w : World)
    (r : Request) (s : NativeFieldVector.State) (control : m.inner.control = .sampling r s)
    (live : Active (shape.numVariables.val-1) m r) (cap : s.phase.consumed.length ≤ 680) :
    let n := shape.numVariables.val-1
    let next := tickExecute shape proof m w
    progress n m + next.2.length ≤ progress n next.1 := by
  let out := NativeFieldVector.execute goldilocksModulus 1 s w
  have cost := ConstructedGoldPbsExternalSamplingCost.collection_cost goldilocksModulus 1 s w
  change out.2.length ≤ 1 ∧ out.1.phase.consumed.length = s.phase.consumed.length+out.2.length*8 ∧ _ at cost
  intro n
  simp only [tickExecute,control,NativeFieldVector.driveExecute]
  change progress n m + (out.2 ++ (NativeFieldVector.finishExecute w out.1).2).length ≤
    progress n (afterField proof m r (NativeFieldVector.finishExecute w out.1).1)
  by_cases done : out.1.remaining = 0
  · simp only [NativeFieldVector.finishExecute,done,ite_true,NativeTranscript.finishField,ObservationReplay.run_bind,
      NativeTranscript.receipt,NativeTranscript.query,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,List.append_nil,
      List.length_append,List.length_cons,List.length_nil]
    apply (Nat.add_le_add_left (by omega : out.2.length + (0+1+1) ≤ 3) _).trans
    exact finished_step m r s n proof control live _ _ cap
  · simp only [NativeFieldVector.finishExecute,done,ite_false,List.append_nil,afterField,NativeGoldPackedZeroVerifier.afterField,
      progress,stage,control]
    rw [cost.2.1]
    omega

private theorem drive_price (s : NativeFieldVector.State) (w : World) (L : ℕ)
    (key : s.phase.pending.input.length+1 ≤ L) (cap : s.phase.consumed.length ≤ 680) (enough : 723 ≤ L) :
    let log := (NativeFieldVector.driveExecute goldilocksModulus 1 s w).2
    observationWork log ≤ log.length*L := by
  let out := NativeFieldVector.execute goldilocksModulus 1 s w
  have cost := ConstructedGoldPbsExternalSamplingCost.collection_cost goldilocksModulus 1 s w
  change out.2.length ≤ 1 ∧ out.1.phase.consumed.length = s.phase.consumed.length+out.2.length*8 ∧
    ClosedByteMachineRootBudget.inputWork out.2 = out.2.length*s.phase.pending.input.length at cost
  have head := Nat.mul_le_mul_left out.2.length key
  rw [Nat.mul_add,Nat.mul_one] at head
  change observationWork (out.2++(NativeFieldVector.finishExecute w out.1).2) ≤ _
  by_cases done : out.1.remaining = 0
  · have used : out.1.phase.consumed.length ≤ 688 := by omega
    have domain : (NativeTranscript.utf8 "HasteBoots consumed field bytes v1").length = 34 := by decide +kernel
    change observationWork (out.2++(NativeFieldVector.finishExecute w out.1).2) ≤
      (out.2++(NativeFieldVector.finishExecute w out.1).2).length*L
    simp only [observationWork,NativeFieldVector.finishExecute,done,ite_true,NativeTranscript.finishField,
      ObservationReplay.run_bind,NativeTranscript.receipt,NativeTranscript.query,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,
      List.append_nil,List.length_append,ClosedByteMachineRootBudget.inputWork_append,cost.2.2,List.length_cons,List.length_nil,
      Nat.add_mul]
    change _ + (out.2.length*s.phase.pending.input.length +
      ((NativeTranscript.utf8 "HasteBoots consumed field bytes v1" ++ out.1.phase.consumed).length +
      ((NativeTranscript.utf8 "HasteBoots consumed field bytes v1" ++ out.1.phase.consumed).length+0))) ≤ _
    rw [List.length_append,domain]
    omega
  · change observationWork (out.2++(NativeFieldVector.finishExecute w out.1).2) ≤
      (out.2++(NativeFieldVector.finishExecute w out.1).2).length*L
    simp only [NativeFieldVector.finishExecute,done,ite_false,List.append_nil,observationWork,cost.2.2]
    omega

private def rate (t : Transcript) (proof : Instance) :=
  t.input.length+45*((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296)+166

private theorem active_price (shape : Shape) (proof : Instance) (w : World) (t : Transcript) (k : ℕ)
    (prices : Prices shape proof ((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296))
    (vars : shape.numVariables.val ≤ 19) (width : shape.width.val = 4)
    (r : Request) (s : NativeFieldVector.State) :
    let out := execute shape proof k (initial t shape proof) w
    out.1.inner.control = .sampling r s → ¬Slow out.2 w →
      Active (shape.numVariables.val-1) out.1 r ∧ s.phase.consumed.length ≤ 680 ∧
      s.phase.pending.input.length+1 ≤ rate t proof := by
  intro out control safe
  have valid := (initialized_bound shape proof w t k _ prices).2
  change (match out.1.inner.control with | .sampling req _ => Active _ out.1 req | _ => True) at valid
  rw [control] at valid
  have hist := (NativeGoldSingleZeroFieldInvariant.initialized_history w t shape proof k).2
  rw [control] at hist
  have count := request_size shape proof t w k r s control vars width
  have bytes := field_limit w r s out.2 hist count safe
  have coherent := (NativeGoldSingleZeroFieldInvariant.initialized w t shape proof k).2
  rw [control] at coherent
  have input := growth_from_prices_le shape proof vars prices t k w
  change out.1.inner.state.transcript.input.length ≤ _ at input
  refine ⟨valid,bytes,?_⟩
  rw [coherent.2.2.1,fieldPhase,ConstructedGoldPbsExternalOpeningVolume.prime_key_size,valid.1]
  have label := valid.2.1
  unfold rate
  omega


private theorem cost_from_prices_le (shape : Shape) (proof : Instance) (t : Transcript) (w : World) (fuel : ℕ)
    (prices : Prices shape proof ((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296))
    (vars : shape.numVariables.val ≤ 19) (width : shape.width.val = 4) :
    let log := (execute shape proof fuel (initial t shape proof) w).2
    ¬Slow log w → log.length ≤ 3957 ∧ observationWork log ≤
      3957*(t.input.length+45*((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296)+166) := by
  let out (k : ℕ) := execute shape proof k (initial t shape proof) w
  let n := shape.numVariables.val-1
  let L := rate t proof
  have envelope (k : ℕ) (r : Request) (s : NativeFieldVector.State) (control : (out k).1.inner.control = .sampling r s)
      (safe : ¬Slow (out k).2 w) := active_price shape proof w t k prices vars width r s control safe
  have enough : 723 ≤ L := by
    change 723 ≤ _+45*(_+296)+166
    omega
  have bound (k : ℕ) (safe : ¬Slow (out k).2 w) :
      (out k).2.length ≤ progress n (out k).1 ∧ observationWork (out k).2 ≤ (out k).2.length*L := by
    induction k with
    | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | succ k ih =>
      let m := (out k).1
      let res := tickExecute shape proof m w
      have step : out (k+1) = (res.1,(out k).2++res.2) := by
        change execute shape proof (k+1) _ w = _
        rw [execute_add]
        simp only [execute,List.append_nil]
        rfl
      have safePrev := ConstructedGoldPbsExternalOpeningCost.safe_of_subset safe (show (out k).2 ⊆ (out (k+1)).2 by
        rw [step]; exact (List.sublist_append_left _ _).subset)
      obtain ⟨count,paid⟩ := ih safePrev
      have finish (moves : progress n m + res.2.length ≤ progress n res.1)
          (cost : observationWork res.2 ≤ res.2.length*L) :
          (out (k+1)).2.length ≤ progress n (out (k+1)).1 ∧ observationWork (out (k+1)).2 ≤ (out (k+1)).2.length*L := by
        rw [step]
        simp only [List.length_append,Nat.add_mul]
        constructor
        · exact (Nat.add_le_add_right count _).trans moves
        · have joined := Nat.add_le_add paid cost
          simp only [observationWork,List.length_append,ClosedByteMachineRootBudget.inputWork_append] at joined ⊢
          omega
      cases control : m.inner.control with
      | failed err =>
        apply finish <;> simp [res,tickExecute,control,observationWork,ClosedByteMachineRootBudget.inputWork]
      | finished claims =>
        apply finish <;> simp [res,tickExecute,control,observationWork,ClosedByteMachineRootBudget.inputWork]
      | sampling r s =>
        obtain ⟨live,cap,key⟩ := envelope k r s control safePrev
        apply finish (sample_step shape proof m w r s control live cap)
        simpa only [res,tickExecute,control] using drive_price s w L key cap enough
      | ready phase =>
        apply finish (ready_step shape proof m w phase control)
        cases prepared : prepare phase shape proof m with
        | inl stopped => simp [res,tickExecute,control,prepared,observationWork,ClosedByteMachineRootBudget.inputWork]
        | inr pair =>
          obtain ⟨next,r⟩ := pair
          let s := NativeFieldVector.initial (fieldPhase r) r.count.val
          have sampling : (out (k+1)).1.inner.control = .sampling r s := by rw [step]; simp only [res,tickExecute,control,prepared]; rfl
          have key := (envelope (k+1) r s sampling safe).2.2
          change (fieldPhase r).pending.input.length+1 ≤ L at key
          simpa only [res,tickExecute,control,prepared,observationWork,ClosedByteMachineRootBudget.inputWork,
            List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,fieldPhase,
            NativeParentLedgerPools.inputOf,Nat.zero_add,Nat.add_zero,Nat.one_mul,Nat.add_comm] using key
  intro log safe
  obtain ⟨count,paid⟩ := bound fuel safe
  have ranks := stage_le n (out fuel).1
  have rounds : n ≤ 18 := by dsimp only [n]; omega
  have H : log.length ≤ 3957 := by
    change (out fuel).2.length ≤ 3957
    unfold progress at count
    cases control : (out fuel).1.inner.control with
    | sampling r s =>
      have cap := (envelope fuel r s control safe).2.1
      simp only [control] at count
      omega
    | _ =>
      simp only [control] at count
      omega
  exact ⟨H,paid.trans (Nat.mul_le_mul_right L H)⟩


private theorem cost_from_prices (shape : Shape) (proof : Instance) (t : Transcript) (w : World) (fuel : ℕ)
    (prices : Prices shape proof ((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296))
    (vars : shape.numVariables.val = 19) (width : shape.width.val = 4) :
    let log := (execute shape proof fuel (initial t shape proof) w).2
    ¬Slow log w → log.length ≤ 3957 ∧ observationWork log ≤
      3957*(t.input.length+45*((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296)+166) := by
  exact cost_from_prices_le shape proof t w fuel prices vars.le width

/-- Counts and prices the whole single zerocheck, including partial runs,
rejections and all retry draws outside the service-wide slow-stream event. -/
theorem hadamard_zero_cost (shape : Shape) (proof : Instance) (t : Transcript) (w : World) (fuel : ℕ)
    (fixed : NativeGoldPbsHadamardShape.build 19 4 16 = some shape) :
    let log := (execute shape proof fuel (initial t shape proof) w).2
    ¬Slow log w → log.length ≤ 3957 ∧ observationWork log ≤
      3957*(t.input.length+45*((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296)+166) := by
  have geometry : ((NativeGoldPbsHadamardShape.build 19 4 16).map (fun s => (s.numVariables.val,s.width.val))).getD (0,0) =
      (19,4) := by decide +kernel
  rw [fixed] at geometry
  obtain ⟨vars,width⟩ := Prod.mk.inj (show (shape.numVariables.val,shape.width.val) = (19,4) from geometry)
  exact cost_from_prices shape proof t w fuel (hadamard_prices shape proof fixed) vars width

open OracleProgram (run)
open ConstructedGoldPbsExternalPacketCodec (requestCodec)
open NativeGoldPbsHadamardContext (Runtime Built construct)
open ConstructedGoldPbsHadamardContext (input)

/-- Complete Hadamard relation on the actual program entry point, including
early preflight rejection, suspended algebra and partial PCS verification. -/
theorem hadamard_cost {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (p : ConstructedGoldPbsExternalSetup.Packet Unit) (w : World) (binding : NativeGoldPbsInnerBinding.Output)
    (bound : (run (NativeGoldPbsInnerBinding.start (NativeGoldPbsParameters.retained bundle)
      (ConstructedGoldPbsExternalSetup.publicSetup roots) p.statement p.proof.payload.sources
      (NativeGoldProfileParent.parent (NativeGoldProfileConstruction.description bundle.specification) roots.id)) w).run.1 = some binding)
    (runtime : Runtime) (attached : runtime.parent = binding.parent) (payload : runtime.proof = p.proof.payload.hadamard)
    (built : Built) (ok : construct (input bundle 8 1 p.proof.payload.sources.evaluations
      (ConstructedGoldPbsExternalSetup.publicSetup roots).br.roots) runtime = some built)
    (choose : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ q ws m v, (run (choose q ws m) v).run.2 = [])
    (mem : M) :
    let b := (requestCodec.encode p).length
    let q := (ClassicalGoldRoleBundle.parameters bundle .coefficients).queries.val
    let log := (run (NativeGoldRelationVerification.program built.context choose mem) w).run.2
    ¬Slow log w → log.length ≤ 5*b+4452 ∧ observationWork log ≤
      16929+3957*(46*b+23783)+324852*(47*b+23665+33*(6865+8*q))+5*b := by
  intro b q
  dsimp only
  let ctx := built.context
  let pre := (run (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row ctx.parent ctx.shape ctx.sources
    ctx.proof.values ctx.proof.openings.val.length) w).run
  have preCost := ConstructedGoldPbsExternalHadamardCost.hadamard_preflight_cost bundle 1 _ _ runtime built ok w
  change pre.2.length ≤ 33 ∧ observationWork pre.2 ≤ 16929 at preCost
  cases ready : pre.1 with
  | mk t prepared =>
    cases prepared with
    | none =>
      have same : (run (NativeGoldRelationVerification.program ctx choose mem) w).run.2 = pre.2 := by
        unfold NativeGoldRelationVerification.program
        simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
        change pre.2++(run _ w).run.2 = _
        rw [show pre.1 = (t,none) from ready]
        simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      rw [same]; intro _
      constructor <;> omega
    | some prepared =>
      have origin := NativeGoldRelationPreflight.begin_origin _ _ _ _ _ _ w t prepared ready
      have parent := origin.2.2.2.2
      subst t
      let algebra := execute ctx.shape ctx.proof.zero ctx.zeroFuel (initial prepared.parent ctx.shape ctx.proof.zero) w
      let openings := (run (NativeGoldRelationVerification.afterZero ctx prepared algebra.1 choose mem) w).run.2
      have same : (run (NativeGoldRelationVerification.program ctx choose mem) w).run.2 = pre.2++(algebra.2++openings) := by
        unfold NativeGoldRelationVerification.program
        simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
        change pre.2++(run _ w).run.2 = _
        rw [ready]
        simp only [NativeGoldRelationVerification.continueProgram,OracleProgram.run_bind,ObservationReplay.run_bind,
          NativeGoldSingleZeroVerifier.run_steps]
        rfl
      rw [same]; intro safe
      have sub : ¬Slow (algebra.2++openings) w := ConstructedGoldPbsExternalOpeningCost.safe_of_subset safe
        (List.sublist_append_right _ _).subset
      have algSafe := ConstructedGoldPbsExternalOpeningCost.safe_of_subset sub (List.sublist_append_left _ _).subset
      have openSafe := ConstructedGoldPbsExternalOpeningCost.safe_of_subset sub (List.sublist_append_right _ _).subset
      have prefixSize := ConstructedGoldPbsExternalHadamardCost.first_challenge_parent_bytes bundle roots p w binding bound
        runtime attached built ok prepared.parent prepared ready
      have alg := hadamard_zero_cost ctx.shape ctx.proof.zero prepared.parent w ctx.zeroFuel
        (ConstructedGoldPbsExternalHadamardCost.fixed_shape _ _ _ _ _ _ ok).2 algSafe
      have equalProof := (NativeGoldPbsHadamardContext.construct_spec _ _ _ ok).2.2.2.2.2.2.1.trans payload
      have parts := packet_parts p
      change (NativeGoldPackedZeroWire.instanceCodec.encode p.proof.payload.hadamard.zero).length+_ ≤ b at parts
      rw [←equalProof] at parts
      have z : (NativeGoldPackedZeroWire.instanceCodec.encode ctx.proof.zero).length ≤ b := (Nat.le_add_right _ _).trans parts
      change prepared.parent.input.length ≤ b+10297 at prefixSize
      have algVolume := alg.2.trans (Nat.mul_le_mul_left 3957 (by omega :
        prepared.parent.input.length+45*((NativeGoldPackedZeroWire.instanceCodec.encode ctx.proof.zero).length+296)+166 ≤ 46*b+23783))
      change observationWork algebra.2 ≤ _ at algVolume
      have algCount : algebra.2.length ≤ 3957 := alg.1
      have openCount := ConstructedGoldPbsExternalOpeningCost.hadamard_after_zero_count bundle p _ runtime built ok payload
        prepared algebra.1 choose quiet mem w openSafe
      have openVolume := hadamard_after_zero_volume bundle roots p w binding bound runtime attached payload built ok prepared.parent
        prepared ready ctx.zeroFuel choose quiet mem openSafe
      change openings.length ≤ 5*b+462 at openCount
      change observationWork openings ≤ 324852*(47*b+23665+33*(6865+8*q))+5*b at openVolume
      have join (x y : List Observation) : observationWork (x++y) = observationWork x+observationWork y := by
        simp only [observationWork,List.length_append,ClosedByteMachineRootBudget.inputWork_append]
        omega
      simp only [join,List.length_append]
      constructor <;> omega

/-- The 544-query role fits these affine allowances at every request size
admitted by the external public and payload shape checks. -/
theorem budget_544 (b : ℕ) (admitted : 6939 ≤ b) :
    5*b+4452 ≤ 6*(1+b) ∧
    16929+3957*(46*b+23783)+324852*(47*b+23665+33*(6865+8*544))+5*b ≤ 34000000*(1+b) := by
  constructor <;> omega


/-- Includes the inner binding and the key and shape guards before the
Hadamard relation. No successful preflight or construction is assumed. -/
theorem hadamard_entry_cost {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (p : ConstructedGoldPbsExternalSetup.Packet Unit) (w : World) (execution : NativeGoldPbsHadamardEntry.Execution)
    (parent : execution.parent = NativeGoldProfileParent.parent (NativeGoldProfileConstruction.description bundle.specification) roots.id)
    (choose : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ q ws m v, (run (choose q ws m) v).run.2 = [])
    (mem : M) :
    let b := (requestCodec.encode p).length
    let q := (ClassicalGoldRoleBundle.parameters bundle .coefficients).queries.val
    let log := (run (NativeGoldPbsHadamardEntry.program (NativeGoldPbsParameters.retained bundle)
      (ConstructedGoldPbsExternalSetup.publicSetup roots) p.statement p.proof.payload execution choose mem) w).run.2
    ¬Slow log w → log.length ≤ 5*b+4492 ∧ observationWork log ≤
      37449+3957*(46*b+23783)+324852*(47*b+23665+33*(6865+8*q))+5*b := by
  intro b q
  dsimp only
  let pp := NativeGoldPbsParameters.retained bundle
  let setup := ConstructedGoldPbsExternalSetup.publicSetup roots
  let binding := (run (NativeGoldPbsInnerBinding.start pp setup p.statement p.proof.payload.sources execution.parent) w).run
  have overhead := ConstructedGoldPbsValidationCost.inner_binding_cost bundle setup p.statement p.proof.payload.sources execution.parent w
  change binding.2.length ≤ 39 ∧ observationWork binding.2 ≤ 20007 at overhead
  unfold NativeGoldPbsHadamardEntry.program
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  change ¬Slow (binding.2++(run (match binding.1 with | none => _ | some _ => _) w).run.2) w → _
  cases bound : binding.1 with
  | none =>
    simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    intro _
    change binding.2.length ≤ _ ∧ observationWork binding.2 ≤ _
    constructor <;> omega
  | some before =>
    have dec : NativeGoldPbsValidation.decomposition (ConstructedGoldPbsExternalSetup.publicSetup roots).config = some (2097152,8) := by
      change NativeGoldPbsValidation.decomposition (ConstructedGoldPbsHadamardEntry.config 1 1) = _
      decide +kernel
    simp only [NativeGoldPbsHadamardEntry.afterBinding,dec]
    split
    · simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      intro _
      change binding.2.length ≤ _ ∧ observationWork binding.2 ≤ _
      constructor <;> omega
    · let key := (run (NativeGoldPbsParameters.publicKey (pp 2) setup.br.context setup.br.roots) w).run
      have keyLog : key.2 = [.hash (NativeGoldPbsParameters.contextInput (pp 2))
          (List.ofFn (InputIndexedOracle.sha512 w (NativeGoldPbsParameters.contextInput (pp 2))))] := by
        simp only [key,NativeGoldPbsParameters.publicKey,OracleProgram.run_bind,ObservationReplay.run_bind,
          NativeGoldPbsParameters.context_exact,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      have keySize := ConstructedGoldPbsSetupInputLengths.context_bytes bundle .key
      change (NativeGoldPbsParameters.contextInput (pp 2)).length ≤ 512 at keySize
      have keyCount : key.2.length = 1 := by rw [keyLog]; rfl
      have keyWork : observationWork key.2 ≤ 513 := by
        rw [keyLog]
        change 1+((NativeGoldPbsParameters.contextInput (pp 2)).length+0) ≤ _
        omega
      have join (x y : List Observation) : observationWork (x++y) = observationWork x+observationWork y := by
        simp only [observationWork,List.length_append,ClosedByteMachineRootBudget.inputWork_append]; omega
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
      generalize kEq : (run (NativeGoldPbsParameters.publicKey _ _ _) w).run.1 = keys
      cases keys with
      | none =>
        simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
        intro _
        change (binding.2++key.2).length ≤ _ ∧ observationWork (binding.2++key.2) ≤ _
        rw [List.length_append,join]
        constructor <;> omega
      | some keys =>
        generalize builtEq : NativeGoldPbsHadamardContext.construct _ _ = constructed
        cases constructed with
        | none =>
          simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
          intro _
          change (binding.2++key.2).length ≤ _ ∧ observationWork (binding.2++key.2) ≤ _
          rw [List.length_append,join]
          constructor <;> omega
        | some built =>
          let rt := NativeGoldPbsHadamardEntry.runtime execution before p.proof.payload
          have formed : construct (input bundle 8 1 p.proof.payload.sources.evaluations setup.br.roots) rt = some built := builtEq
          let rel := (run (NativeGoldRelationVerification.program built.context choose mem) w).run.2
          simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
          intro safe
          change ¬Slow (binding.2++(key.2++rel)) w at safe
          have relSafe := ConstructedGoldPbsExternalOpeningCost.safe_of_subset safe
            (((List.sublist_append_right key.2 rel).trans (List.sublist_append_right binding.2 _)).subset)
          have origin : (run (NativeGoldPbsInnerBinding.start pp setup p.statement p.proof.payload.sources
            (NativeGoldProfileParent.parent (NativeGoldProfileConstruction.description bundle.specification) roots.id)) w).run.1 = some before := by
            rw [←parent]; exact bound
          have paid := hadamard_cost bundle roots p w before origin rt rfl rfl built formed choose quiet mem relSafe
          change rel.length ≤ 5*b+4452 ∧ observationWork rel ≤ 16929+3957*(46*b+23783)+324852*(47*b+23665+33*(6865+8*q))+5*b at paid
          change (binding.2++(key.2++rel)).length ≤ _ ∧ observationWork (binding.2++(key.2++rel)) ≤ _
          simp only [List.length_append,join]
          constructor <;> omega

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost

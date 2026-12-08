module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalComparisonCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
open ConstructedGoldClassicalRadixEntry (Context loopInput)
open NativeGoldPbsRadixLoop (Call prepare advance Progress)
open NativeTranscript (Observation)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open ConstructedGoldPbsExternalPacketCodec (radixCodec requestCodec)
open ConstructedGoldPbsExternalSetup (Packet)
open ClassicalGoldRoleBundle (parameters)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

set_option maxRecDepth 6000

/-- The registered body log at the actual linear handoff of a radix half. -/
def halfBodyLog {M : Type} (ctx : NativeGoldRadixProgram.Context) (w : World) :
    NativeGoldRadixProgram.Outcome M → List Observation
  | .lookup reached _ => (registeredRun (NativeGoldRadixProgram.lookupContext ctx reached) w).2
  | _ => []

private def openingBytes (p : NativeGoldRadixProgram.Proof) :=
  (p.comparisons.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length+
  (p.comparisons.sourceOpening.val.flatMap NativeGoldBatchOpening.codec.encode).length

private theorem half_bytes (p : NativeGoldRadixProgram.Proof) :
    linearProofBytes p+openingBytes p ≤ (radixCodec.encode p).length := by
  simp only [linearProofBytes,openingBytes,radixCodec,NativePrefixCodec.transport,NativePrefixCodec.product,
    Equiv.coe_fn_symm_mk,SharedProofByteCodec.encode,NativePrefixCodec.vector,List.length_append]
  omega

private theorem linear_volume_only (p l b v : ℕ) (fits : l ≤ b) (charge : v ≤ 180000*(p+l+216129)+5*l) :
    v ≤ 426100*(p+b+1510213+25291)+5*b :=
  charge.trans (Nat.add_le_add (Nat.mul_le_mul (by decide) (by omega)) (Nat.mul_le_mul_left 5 fits))

/-- A half charges its linear proof and opening lists once and isolates its actual registered body.
The parent passed by a successful advance obeys the size bound on every history. -/
theorem radix_half_cost {M : Type} (ctx : Context M) (half : ℕ) (call : Call) (before : Progress M) (w : World)
    (fixed : (loopInput ctx).setup.config = ConstructedGoldPbsHadamardEntry.config 1 1)
    (selected : prepare (loopInput ctx) half = some call)
    (qs : (parameters ctx.ntt.bundle .coefficients).queries.val = 544) (qh : (parameters ctx.ntt.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.ntt.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.ntt.batch p ws m) v).run.2 = []) :
    let child := call.context (loopInput ctx).runtime before.parent
    let full := (run (NativeGoldRadixProgram.program child ctx.ntt.single ctx.ntt.batch before.memory) w).run
    let body := halfBodyLog child w full.1
    let B := (radixCodec.encode call.proof).length
    let limit := before.parent.input.length+B+1510213
    (∀ after, advance before call full.1 = some after → after.parent.input.length ≤ limit) ∧
      (¬Slow full.2 w → full.2.length ≤ body.length+5*B+952 ∧
        observationWork full.2 ≤ observationWork body+426100*(limit+25291)+5*B) := by
  intro child full body B limit
  have roles := prepared_sources ctx half call fixed selected
  have space := half_bytes call.proof
  change linearProofBytes call.proof+openingBytes call.proof ≤ B at space
  obtain ⟨_,_,_,_,_,_,_,_,_,_,callEq⟩ := NativeGoldPbsRadixLoop.prepare_spec _ _ _ selected
  have params : child.input.config.bits.val = 8 ∧ child.input.config.repetitions.val = 1 := by
    dsimp only [child,Call.context]; rw [callEq]; simp only [fixed]; exact ⟨rfl,rfl⟩
  obtain ⟨pre,split,front⟩ := before_lookup child ctx.ntt.bundle roles w qs ctx.ntt.single single ctx.ntt.batch before.memory
  change full.2 = pre++lookupLog child ctx.ntt.single ctx.ntt.batch w full.1 at split
  have linear := fun (safe : ¬Slow pre w) => front safe
  change ¬Slow pre w → pre.length ≤ 5*linearProofBytes call.proof+585 ∧
    observationWork pre ≤ 180000*(before.parent.input.length+linearProofBytes call.proof+216129)+5*linearProofBytes call.proof at linear
  by_cases seen : ∃ reached out, full.1 = .lookup reached out
  · obtain ⟨reached,out,ran⟩ := seen
    let l := NativeGoldRadixProgram.lookupContext child reached
    let log := lookupLog child ctx.ntt.single ctx.ntt.batch w (.lookup reached out)
    have parent := lookup_parent child ctx.ntt.bundle roles w qs ctx.ntt.single single ctx.ntt.batch before.memory reached out ran
    change l.parent.input.length ≤ before.parent.input.length+linearProofBytes call.proof+215646 at parent
    have comp := comparison_lookup_cost child ctx.ntt.bundle roles params.1 params.2 ctx.ntt.single ctx.ntt.batch before.memory
      w reached out ran qs qh single batch
    let cap := l.parent.input.length+(call.proof.comparisons.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length+
      (call.proof.comparisons.sourceOpening.val.flatMap NativeGoldBatchOpening.codec.encode).length+1294567
    change (∀ p progress r, out.phase = .batches p progress r → (deferredParent r).input.length ≤ cap) ∧
      (¬Slow log w → log.length ≤ (registeredRun l w).2.length+5*openingBytes call.proof+367 ∧
        observationWork log ≤ observationWork (registeredRun l w).2+246100*(cap+25291)+5*openingBytes call.proof+8721) at comp
    have capLe : cap ≤ limit := by dsimp only [openingBytes] at space; dsimp only [cap,limit]; omega
    rw [ran] at split
    change full.2 = pre++log at split
    refine ⟨?_,?_⟩
    · intro after moved
      obtain ⟨r,o,c,same,done,rfl⟩ := NativeGoldPbsRadixLoop.advance_spec _ _ _ _ moved
      rw [ran] at same
      cases same
      exact (comp.1 _ _ _ (NativeGoldRadixProgram.completion_spec _ _ done)).trans capLe
    · rw [split]
      intro safe
      obtain ⟨n,v⟩ := linear (safe_of_subset safe (List.subset_append_left ..))
      obtain ⟨h,u⟩ := comp.2 (safe_of_subset safe (List.subset_append_right ..))
      have recorded : body = (registeredRun l w).2 := by dsimp only [body]; rw [ran]; rfl
      rw [recorded,List.length_append,join]
      dsimp only [limit] at *
      exact ⟨by omega,by omega⟩
  · have noBody : body = [] ∧ lookupLog child ctx.ntt.single ctx.ntt.batch w full.1 = [] := by
      dsimp only [body]
      cases eq : full.1 <;> first | exact ⟨rfl,rfl⟩ | exact (seen ⟨_,_,eq⟩).elim
    rw [noBody.2,List.append_nil] at split
    refine ⟨?_,?_⟩
    · intro after moved
      obtain ⟨r,o,_,same,_⟩ := NativeGoldPbsRadixLoop.advance_spec _ _ _ _ moved
      exact (seen ⟨r,o,same⟩).elim
    · rw [split,noBody.1]
      intro safe
      obtain ⟨n,v⟩ := linear safe
      change pre.length ≤ 0+5*B+952 ∧ observationWork pre ≤ 0+426100*(limit+25291)+5*B
      simp only [Nat.zero_add]
      exact ⟨by omega,linear_volume_only _ _ B _ (by omega) v⟩

/-- Ordered registered body observations of exactly the halves reached by the verifier. -/
def radixBodyLogs {M : Type} (ctx : Context M) (w : World) : ℕ → ℕ → Progress M → List Observation
  | _,0,_ => []
  | half,count+1,before => match prepare (loopInput ctx) half with
    | none => []
    | some call =>
      let child := call.context (loopInput ctx).runtime before.parent
      let out := (run (NativeGoldRadixProgram.program child ctx.ntt.single ctx.ntt.batch before.memory) w).run.1
      halfBodyLog child w out ++ match advance before call out with
        | none => []
        | some after => radixBodyLogs ctx w (half+1) count after

def radixProgress {M : Type} : NativeGoldPbsRadixLoop.Result M → Progress M
  | .done p | .unavailable p _ | .stopped p _ _ => p

private def remainingBytes {M : Type} (ctx : Context M) (half : ℕ) :=
  (((loopInput ctx).proofs.val.drop half).flatMap radixCodec.encode).length

private theorem remaining_split {M : Type} (ctx : Context M) (half : ℕ) (call : Call)
    (sel : prepare (loopInput ctx) half = some call) :
    remainingBytes ctx half = (radixCodec.encode call.proof).length+remainingBytes ctx (half+1) := by
  obtain ⟨_,_,_,_,proof,_,_,_,found,_,rfl⟩ := NativeGoldPbsRadixLoop.prepare_spec _ _ _ sel
  obtain ⟨idx,same⟩ := List.getElem?_eq_some_iff.mp found
  unfold remainingBytes
  rw [List.drop_eq_getElem_cons idx,same,List.flatMap_cons,List.length_append]

private theorem loop_cost {M : Type} (ctx : Context M) (w : World)
    (fixed : (loopInput ctx).setup.config = ConstructedGoldPbsHadamardEntry.config 1 1)
    (qs : (parameters ctx.ntt.bundle .coefficients).queries.val = 544) (qh : (parameters ctx.ntt.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.ntt.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.ntt.batch p ws m) v).run.2 = [])
    (cap half count : ℕ) (before : Progress M)
    (room : before.parent.input.length+remainingBytes ctx half+count*1510213 ≤ cap) :
    let full := (run (NativeGoldPbsRadixLoop.loop (loopInput ctx) ctx.ntt.single ctx.ntt.batch half count before) w).run
    let core := radixBodyLogs ctx w half count before
    (radixProgress full.1).parent.input.length ≤ cap ∧ (¬Slow full.2 w →
      full.2.length ≤ core.length+5*remainingBytes ctx half+952*count ∧
      observationWork full.2 ≤ observationWork core+count*(426100*(cap+25291))+5*remainingBytes ctx half) := by
  induction count generalizing half before with
  | zero =>
    change before.parent.input.length ≤ cap ∧ (_ → 0 ≤ _ ∧ 0 ≤ _)
    exact ⟨by omega,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  | succ count ih =>
    cases sel : prepare (loopInput ctx) half with
    | none =>
      simp only [NativeGoldPbsRadixLoop.loop,sel,run,CanonicalTranscriptSampler.run_pure,radixProgress,radixBodyLogs]
      exact ⟨by omega,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
    | some call =>
      let child := call.context (loopInput ctx).runtime before.parent
      let step := (run (NativeGoldRadixProgram.program child ctx.ntt.single ctx.ntt.batch before.memory) w).run
      let head := halfBodyLog child w step.1
      let B := (radixCodec.encode call.proof).length
      let bound := before.parent.input.length+B+1510213
      have price := radix_half_cost ctx half call before w fixed sel qs qh single batch
      change (∀ after, advance before call step.1 = some after → after.parent.input.length ≤ bound) ∧
        (¬Slow step.2 w → step.2.length ≤ head.length+5*B+952 ∧
        observationWork step.2 ≤ observationWork head+426100*(bound+25291)+5*B) at price
      have bytes := remaining_split ctx half call sel
      change remainingBytes ctx half = B+remainingBytes ctx (half+1) at bytes
      have left : bound+remainingBytes ctx (half+1)+count*1510213 ≤ cap := by dsimp only [bound]; omega
      let next := fun (o : Option (Progress M)) => match o with
        | none => OracleProgram.Program.pure (NativeGoldPbsRadixLoop.Result.stopped before call step.1)
        | some after => NativeGoldPbsRadixLoop.loop (loopInput ctx) ctx.ntt.single ctx.ntt.batch (half+1) count after
      let nextBody := fun (o : Option (Progress M)) => match o with
        | none => []
        | some after => radixBodyLogs ctx w (half+1) count after
      have actual : (run (NativeGoldPbsRadixLoop.loop (loopInput ctx) ctx.ntt.single ctx.ntt.batch half (count+1) before) w).run =
          ((run (next (advance before call step.1)) w).run.1,step.2++(run (next (advance before call step.1)) w).run.2) := by
        simp only [NativeGoldPbsRadixLoop.loop,sel,OracleProgram.run_bind,ObservationReplay.run_bind]
        rfl
      have bodies : radixBodyLogs ctx w half (count+1) before = head++nextBody (advance before call step.1) := by
        simp only [radixBodyLogs,sel]; rfl
      dsimp only
      rw [actual,bodies]
      cases moved : advance before call step.1 with
      | none =>
        change before.parent.input.length ≤ cap ∧ (¬Slow (step.2++[]) w →
          (step.2++[]).length ≤ (head++[]).length+5*remainingBytes ctx half+952*(count+1) ∧
          observationWork (step.2++[]) ≤ observationWork (head++[])+(count+1)*(426100*(cap+25291))+5*remainingBytes ctx half)
        simp only [List.append_nil,Nat.add_mul,Nat.one_mul]
        refine ⟨by omega,?_⟩
        intro safe
        obtain ⟨h,v⟩ := price.2 safe
        have unit := Nat.mul_le_mul_left 426100 (Nat.add_le_add_right (show bound ≤ cap by omega) 25291)
        have units := unit.trans (Nat.le_add_left (426100*(cap+25291)) (count*(426100*(cap+25291))))
        exact ⟨by omega,v.trans (Nat.add_le_add (Nat.add_le_add_left units _) (Nat.mul_le_mul_left 5 (by omega)))⟩
      | some after =>
        let tail := (run (NativeGoldPbsRadixLoop.loop (loopInput ctx) ctx.ntt.single ctx.ntt.batch (half+1) count after) w).run
        let rest := radixBodyLogs ctx w (half+1) count after
        have grow := price.1 after moved
        obtain ⟨last,tailCost⟩ := ih (half+1) after (by omega)
        refine ⟨last,?_⟩
        change ¬Slow (step.2++tail.2) w →
          (step.2++tail.2).length ≤ (head++rest).length+5*remainingBytes ctx half+952*(count+1) ∧
          observationWork (step.2++tail.2) ≤ observationWork (head++rest)+(count+1)*(426100*(cap+25291))+5*remainingBytes ctx half
        intro safe
        obtain ⟨h,v⟩ := price.2 (safe_of_subset safe (List.subset_append_left ..))
        obtain ⟨n,u⟩ := tailCost (safe_of_subset safe (List.subset_append_right ..))
        change tail.2.length ≤ rest.length+5*remainingBytes ctx (half+1)+952*count at n
        change observationWork tail.2 ≤ observationWork rest+count*(426100*(cap+25291))+5*remainingBytes ctx (half+1) at u
        rw [List.length_append,List.length_append,join,join]
        simp only [Nat.add_mul,Nat.one_mul]
        exact ⟨by omega,by omega⟩

/-- Both halves of the actual radix loop, including a stop at any stage. Their registered body logs
are the only unpriced component on ordinary field histories. -/
theorem radix_pair_packet_cost {M : Type} (ctx : Context M) (roots : ConstructedGoldPbsExternalSetup.Roots) (p : Packet Unit)
    (mem : M) (w : World) (prior : ConstructedGoldClassicalNttEntry.Prefix M)
    (shape : NativeGoldNttRelationWire.Shape) (ntt : NativeGoldPbsNttLoop.Progress M)
    (setup : (ConstructedGoldClassicalPbsEntry.expected ctx.ntt.id ctx.ntt.lutStep ctx.ntt.repetitions
      ctx.ntt.binary ctx.ntt.switching).inner = ConstructedGoldPbsExternalSetup.publicSetup roots)
    (id : ctx.ntt.id = roots.id) (statement : ctx.ntt.statement = p.statement) (payload : ctx.ntt.proof = p.proof)
    (entered : (run (ConstructedGoldClassicalNttEntry.program ctx.ntt mem) w).run.1 = .verification prior shape (.done ntt))
    (qs : (parameters ctx.ntt.bundle .coefficients).queries.val = 544) (qh : (parameters ctx.ntt.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.ntt.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.ntt.batch p ws m) v).run.2 = [])
    (safeNtt : ¬Slow (run (ConstructedGoldClassicalNttEntry.tailProgram ctx.ntt prior shape) w).run.2 w) :
    let b := (requestCodec.encode p).length
    let D := (p.proof.payload.decomposition.val.flatMap radixCodec.encode).length
    let cap := 3*b+D+4500179
    let tail := (run (ConstructedGoldClassicalRadixEntry.tailProgram ctx ntt) w).run
    let core := radixBodyLogs ctx w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    D ≤ b ∧ (radixProgress tail.1).parent.input.length ≤ cap ∧ (¬Slow tail.2 w →
      tail.2.length ≤ core.length+5*D+1904 ∧ observationWork tail.2 ≤ observationWork core+852200*(cap+25291)+5*D) := by
  intro b D cap tail core
  have size : remainingBytes ctx 0 = D := by
    change ((ctx.ntt.proof.payload.decomposition.val.drop 0).flatMap radixCodec.encode).length = D
    rw [payload,List.drop_zero]
  have bytes : D ≤ b := by
    dsimp only [D,b]
    simp only [requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,ConstructedGoldPbsExternalPacketCodec.headerCodec,
      NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,NativePrefixCodec.vector,List.length_append]
    omega
  have parent := (ConstructedGoldPbsExternalNttLoopCost.handoff_loop_cost ctx.ntt roots p mem w prior shape (.done ntt)
    setup id statement payload entered qs batch safeNtt).2.2 ntt rfl
  change ntt.parent.input.length ≤ 3*b+1479753 at parent
  have fixed := congrArg NativeGoldPbsSetupWire.Setup.config setup
  have room : ntt.parent.input.length+remainingBytes ctx 0+2*1510213 ≤ cap := by dsimp only [cap]; omega
  obtain ⟨last,charge⟩ := loop_cost ctx w fixed qs qh single batch cap 0 2 ⟨ntt.parent,ntt.memory,[]⟩ room
  refine ⟨bytes,last,?_⟩
  intro safe
  obtain ⟨n,v⟩ := charge safe
  change tail.2.length ≤ core.length+5*remainingBytes ctx 0+952*2 at n
  change observationWork tail.2 ≤ observationWork core+2*(426100*(cap+25291))+5*remainingBytes ctx 0 at v
  rw [size] at n v
  exact ⟨n,by simpa only [←Nat.mul_assoc] using v⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost

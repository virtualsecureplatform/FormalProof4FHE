module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixPairCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixPairCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
open ConstructedGoldClassicalRadixEntry (Context loopInput)
open NativeGoldPbsRadixLoop (Call prepare advance Progress)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ClassicalGoldRoleBundle (parameters)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- Check the effective fuel of just the registered bodies reached by these radix calls. -/
def shortRadixBodies {M : Type} (ctx : Context M) (w : World) : ℕ → ℕ → Progress M → Prop
  | _,0,_ => True
  | half,count+1,before => ∀ call, prepare (loopInput ctx) half = some call →
    let child := call.context (loopInput ctx).runtime before.parent
    let out := (run (NativeGoldRadixProgram.program child ctx.ntt.single ctx.ntt.batch before.memory) w).run.1
    (∀ reached result, out = .lookup reached result → shortComparison (NativeGoldRadixProgram.lookupContext child reached) w) ∧
    ∀ after, advance before call out = some after → shortRadixBodies ctx w (half+1) count after

/-- A verifier using three fixed small fuel limits meets the effective-fuel test on every history. -/
theorem short_radix_bodies_of_fuel {M : Type} (ctx : Context M) (w : World) (half count : ℕ) (before : Progress M)
    (f : ctx.lookupFuel ≤ 1024) (g : ctx.equalityFuel ≤ 8192) (t : ctx.scalarFuel ≤ 512) :
    shortRadixBodies ctx w half count before := by
  induction count generalizing half before with
  | zero => trivial
  | succ count ih =>
    intro call selected
    exact ⟨fun _ _ _ => Or.inl ⟨f,g,t⟩,fun after _ => ih (half+1) after⟩

private theorem short_half_body {M : Type} (ctx : Context M) (half : ℕ) (call : Call) (before : Progress M) (w : World)
    (b : ℕ) (minimum : 139264 ≤ b)
    (fixed : (loopInput ctx).setup.config = ConstructedGoldPbsHadamardEntry.config 1 1)
    (selected : prepare (loopInput ctx) half = some call)
    (room : before.parent.input.length+(ConstructedGoldPbsExternalPacketCodec.radixCodec.encode call.proof).length+215646 ≤ 4*b+4500179)
    (qs : (parameters ctx.ntt.bundle .coefficients).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.ntt.single p ws m) v).run.2 = []) :
    let child := call.context (loopInput ctx).runtime before.parent
    let out := (run (NativeGoldRadixProgram.program child ctx.ntt.single ctx.ntt.batch before.memory) w).run.1
    (∀ r o, out = .lookup r o → shortComparison (NativeGoldRadixProgram.lookupContext child r) w) →
      (halfBodyLog child w out).length ≤ 30268 ∧ observationWork (halfBodyLog child w out) ≤ 1710000*(1+b) := by
  intro child out allowed
  have roles := prepared_sources ctx half call fixed selected
  obtain ⟨_,_,_,_,_,_,_,_,_,_,callEq⟩ := NativeGoldPbsRadixLoop.prepare_spec _ _ _ selected
  have params : child.input.config.bits.val = 8 ∧ child.input.config.repetitions.val = 1 := by
    dsimp only [child,Call.context]; rw [callEq]; simp only [fixed]; exact ⟨rfl,rfl⟩
  cases eq : out <;> try exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  rename_i reached result
  let l := NativeGoldRadixProgram.lookupContext child reached
  let check := fun f g t => (run (NativeRegisteredLookup.protocol NativeGoldBlockCode.description.row l.registry l.helper l.parent
    l.requests l.proof f g t) w).run
  have start := lookup_parent child ctx.ntt.bundle roles w qs ctx.ntt.single single ctx.ntt.batch before.memory reached result eq
  have bytes := half_bytes call.proof
  change l.parent.input.length ≤ before.parent.input.length+linearProofBytes call.proof+215646 at start
  have bound : l.parent.input.length ≤ 4*b+4500179 := by omega
  have low (f g t : ℕ) (hf : f ≤ 1024) (hg : g ≤ 8192) (ht : t ≤ 512) :
      (check f g t).2.length ≤ 30268 ∧ observationWork (check f g t).2 ≤ 1710000*(1+b) := by
    have cost := (comparison_protocol_cost child ctx.ntt.bundle roles params.1 params.2 ctx.ntt.single ctx.ntt.batch
      before.memory w reached result eq f g t).1
    let init := 4096+1470*f+760*g
    let key := init+4096*t
    change (check f g t).2.length ≤ 60+(4*f+3*g)+3*t ∧ observationWork (check f g t).2 ≤
      6*l.parent.input.length+826368+(4*f+3*g)*init+3*t*(key+2)+2*key at cost
    have ci : init ≤ 7735296 := by dsimp only [init]; omega
    have ck : key ≤ 9832448 := by dsimp only [key]; omega
    have pre := Nat.mul_le_mul (show 4*f+3*g ≤ 28672 by omega) ci
    have tail := Nat.mul_le_mul (show 3*t ≤ 1536 by omega) (show key+2 ≤ 9832450 by omega)
    exact ⟨by omega,by omega⟩
  change (check l.lookupFuel l.equalityFuel l.scalarFuel).2.length ≤ 30268 ∧
    observationWork (check l.lookupFuel l.equalityFuel l.scalarFuel).2 ≤ 1710000*(1+b)
  have short : shortComparison l w := allowed reached result eq
  rcases short with ⟨hf,hg,ht⟩ | ⟨f,g,t,hf,hg,ht,lf,lg,lt,r,closed⟩
  · exact low _ _ _ hf hg ht
  · have same := closed_protocol_extra _ _ _ _ _ _ f g t (l.lookupFuel-f) (l.equalityFuel-g) (l.scalarFuel-t) w r closed
    change check (f+(l.lookupFuel-f)) (g+(l.equalityFuel-g)) (t+(l.scalarFuel-t)) = check f g t at same
    rw [show f+(l.lookupFuel-f) = l.lookupFuel by omega,show g+(l.equalityFuel-g) = l.equalityFuel by omega,
      show t+(l.scalarFuel-t) = l.scalarFuel by omega] at same
    rw [same]; exact low f g t hf hg ht

private theorem short_body_loop {M : Type} (ctx : Context M) (w : World) (b : ℕ) (minimum : 139264 ≤ b)
    (fixed : (loopInput ctx).setup.config = ConstructedGoldPbsHadamardEntry.config 1 1)
    (qs : (parameters ctx.ntt.bundle .coefficients).queries.val = 544) (qh : (parameters ctx.ntt.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.ntt.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.ntt.batch p ws m) v).run.2 = [])
    (half count : ℕ) (before : Progress M)
    (room : before.parent.input.length+remainingBytes ctx half+count*1510213 ≤ 4*b+4500179)
    (short : shortRadixBodies ctx w half count before) :
    let log := radixBodyLogs ctx w half count before
    log.length ≤ count*30268 ∧ observationWork log ≤ count*(1710000*(1+b)) := by
  induction count generalizing half before with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ count ih =>
    cases selected : prepare (loopInput ctx) half with
    | none => simp only [radixBodyLogs,selected]; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | some call =>
      let child := call.context (loopInput ctx).runtime before.parent
      let out := (run (NativeGoldRadixProgram.program child ctx.ntt.single ctx.ntt.batch before.memory) w).run.1
      let head := halfBodyLog child w out
      have space := remaining_split ctx half call selected
      have shortAt := short call selected
      have first := short_half_body ctx half call before w b minimum fixed selected (by omega) qs single shortAt.1
      change head.length ≤ 30268 ∧ observationWork head ≤ 1710000*(1+b) at first
      simp only [radixBodyLogs,selected]
      change (head++(match advance before call out with | none => [] | some after => radixBodyLogs ctx w (half+1) count after)).length ≤ _ ∧
        observationWork (head++(match advance before call out with | none => [] | some after => radixBodyLogs ctx w (half+1) count after)) ≤ _
      cases moved : advance before call out with
      | none =>
        simp only [List.append_nil,Nat.add_mul,Nat.one_mul]
        exact ⟨by omega,first.2.trans (Nat.le_add_left _ _)⟩
      | some after =>
        have grew := (radix_half_cost ctx half call before w fixed selected qs qh single batch).1 after moved
        change after.parent.input.length ≤ before.parent.input.length+(ConstructedGoldPbsExternalPacketCodec.radixCodec.encode call.proof).length+1510213 at grew
        have tail := ih (half+1) after (by omega) (shortAt.2 _ moved)
        rw [List.length_append,join]
        simp only [Nat.add_mul,Nat.one_mul]
        exact ⟨by omega,(Nat.add_le_add first.2 tail.2).trans_eq (Nat.add_comm ..)⟩

open ConstructedGoldPbsExternalSetup (Packet)
open ConstructedGoldPbsExternalPacketCodec (requestCodec radixCodec)

/-- Each body completed within smaller fuel limits, or ran with those limits directly. Their joint work
then fits the packet allowance, even if the second half stops partway through verification. -/
theorem radix_pair_short_allowance {M : Type} (ctx : Context M) (roots : ConstructedGoldPbsExternalSetup.Roots) (p : Packet Unit)
    (mem : M) (w : World) (prior : ConstructedGoldClassicalNttEntry.Prefix M)
    (shape : NativeGoldNttRelationWire.Shape) (ntt : NativeGoldPbsNttLoop.Progress M)
    (setup : (ConstructedGoldClassicalPbsEntry.expected ctx.ntt.id ctx.ntt.lutStep ctx.ntt.repetitions
      ctx.ntt.binary ctx.ntt.switching).inner = ConstructedGoldPbsExternalSetup.publicSetup roots)
    (id : ctx.ntt.id = roots.id) (statement : ctx.ntt.statement = p.statement) (payload : ctx.ntt.proof = p.proof)
    (entered : (run (ConstructedGoldClassicalNttEntry.program ctx.ntt mem) w).run.1 = .verification prior shape (.done ntt))
    (qs : (parameters ctx.ntt.bundle .coefficients).queries.val = 544) (qh : (parameters ctx.ntt.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.ntt.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.ntt.batch p ws m) v).run.2 = [])
    (safeNtt : ¬Slow (run (ConstructedGoldClassicalNttEntry.tailProgram ctx.ntt prior shape) w).run.2 w)
    (short : shortRadixBodies ctx w 0 2 ⟨ntt.parent,ntt.memory,[]⟩) :
    let b := (requestCodec.encode p).length
    let log := radixBodyLogs ctx w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    log.length ≤ b/2 ∧ observationWork log ≤ 3420000*(1+b) := by
  intro b log
  have minimum := ConstructedGoldPbsExternalNttLoopCost.handoff_request_minimum ctx.ntt p mem w prior shape ntt payload entered
  change 139264 ≤ b at minimum
  have bytes := (radix_pair_packet_cost ctx roots p mem w prior shape ntt setup id statement payload entered qs qh single batch safeNtt).1
  have initial := (ConstructedGoldPbsExternalNttLoopCost.handoff_loop_cost ctx.ntt roots p mem w prior shape (.done ntt)
    setup id statement payload entered qs batch safeNtt).2.2 ntt rfl
  change ntt.parent.input.length ≤ 3*b+1479753 at initial
  have room : remainingBytes ctx 0 ≤ b := by
    change ((ctx.ntt.proof.payload.decomposition.val.drop 0).flatMap radixCodec.encode).length ≤ b
    rw [payload,List.drop_zero]; exact bytes
  have fixed := congrArg NativeGoldPbsSetupWire.Setup.config setup
  have charge := short_body_loop ctx w b minimum fixed qs qh single batch 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    (show ntt.parent.input.length+remainingBytes ctx 0+2*1510213 ≤ 4*b+4500179 by omega) short
  change log.length ≤ 2*30268 ∧ observationWork log ≤ 2*(1710000*(1+b)) at charge
  exact ⟨by omega,by simpa only [←Nat.mul_assoc] using charge.2⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost

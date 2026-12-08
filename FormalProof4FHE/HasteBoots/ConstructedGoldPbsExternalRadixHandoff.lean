module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
open NativeGoldPbsRadixLoop (Call prepare)
open ConstructedGoldClassicalRadixEntry (Context loopInput)
open ConstructedGoldPbsExternalSetup (Packet Roots publicSetup)
open ConstructedGoldPbsExternalPacketCodec (requestCodec radixCodec)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalVerifier (observationWork)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- The chosen half's original linear proof occurs inside the canonical request. -/
theorem prepared_linear_bytes {M : Type} (ctx : Context M) (p : Packet Unit) (half : ℕ) (call : Call)
    (payload : ctx.ntt.proof = p.proof) (prepared : prepare (loopInput ctx) half = some call) :
    linearProofBytes call.proof ≤ (requestCodec.encode p).length := by
  obtain ⟨_,_,_,_,proof,_,_,_,found,_,rfl⟩ := NativeGoldPbsRadixLoop.prepare_spec _ _ _ prepared
  change ctx.ntt.proof.payload.decomposition.val[half]? = some proof at found
  rw [payload] at found
  have member := ConstructedGoldPbsExternalZeroGrowth.member_bytes radixCodec.encode _ proof (List.mem_of_getElem? found)
  have child : linearProofBytes proof ≤ (radixCodec.encode proof).length := by
    simp only [linearProofBytes,radixCodec,NativePrefixCodec.transport,NativePrefixCodec.product,
      Equiv.coe_fn_symm_mk,List.length_append]
    omega
  apply (child.trans member).trans
  simp only [requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,
    ConstructedGoldPbsExternalPacketCodec.headerCodec,NativePrefixCodec.transport,NativePrefixCodec.product,
    Equiv.coe_fn_symm_mk,NativePrefixCodec.vector,List.length_append]
  omega

private theorem packet_volume (p s b v : ℕ) (parent : p ≤ 3*b+1479753) (size : s ≤ b)
    (volume : v ≤ 180000*(p+s+216129)+5*s) : v ≤ 180000*(4*b+1695882)+5*b := by
  exact volume.trans (Nat.add_le_add (Nat.mul_le_mul_left 180000 (by omega)) (Nat.mul_le_mul_left 5 size))

/-- After all seventeen transforms, price the first actual radix call through
its linear verification, even if its subsequent lookup rejects. -/
theorem first_radix_handoff {M : Type} (ctx : Context M) (roots : Roots) (p : Packet Unit)
    (mem : M) (w : World) (prior : ConstructedGoldClassicalNttEntry.Prefix M)
    (shape : NativeGoldNttRelationWire.Shape) (ntt : NativeGoldPbsNttLoop.Progress M) (call : Call)
    (setup : (ConstructedGoldClassicalPbsEntry.expected ctx.ntt.id ctx.ntt.lutStep ctx.ntt.repetitions
      ctx.ntt.binary ctx.ntt.switching).inner = publicSetup roots)
    (id : ctx.ntt.id = roots.id) (statement : ctx.ntt.statement = p.statement) (payload : ctx.ntt.proof = p.proof)
    (entered : (run (ConstructedGoldClassicalNttEntry.program ctx.ntt mem) w).run.1 = .verification prior shape (.done ntt))
    (prepared : prepare (loopInput ctx) 0 = some call)
    (profile : (ClassicalGoldRoleBundle.parameters ctx.ntt.bundle .coefficients).queries.val = 544)
    (single : ∀ p ws m w, (run (ctx.ntt.single p ws m) w).run.2 = [])
    (batch : ∀ p ws m w, (run (ctx.ntt.batch p ws m) w).run.2 = [])
    (safeNtt : ¬Slow (run (ConstructedGoldClassicalNttEntry.tailProgram ctx.ntt prior shape) w).run.2 w) :
    let b := (requestCodec.encode p).length
    let child := call.context (loopInput ctx).runtime ntt.parent
    let full := (run (NativeGoldRadixProgram.program child ctx.ntt.single ctx.ntt.batch ntt.memory) w).run
    (∃ pre, full.2 = pre ++ lookupLog child ctx.ntt.single ctx.ntt.batch w full.1 ∧
      (¬Slow pre w → pre.length ≤ 5*b+585 ∧ observationWork pre ≤ 180000*(4*b+1695882)+5*b)) ∧
    ∀ reached out, full.1 = .lookup reached out → reached.linear.parent.input.length ≤ 4*b+1695399 := by
  intro b child full
  have size := prepared_linear_bytes ctx p 0 call payload prepared
  change linearProofBytes call.proof ≤ b at size
  have fixed : (loopInput ctx).setup.config = ConstructedGoldPbsHadamardEntry.config 1 1 :=
    congrArg NativeGoldPbsSetupWire.Setup.config setup
  have roles := prepared_sources ctx 0 call fixed prepared
  have parent := (ConstructedGoldPbsExternalNttLoopCost.handoff_loop_cost ctx.ntt roots p mem w prior shape (.done ntt)
    setup id statement payload entered profile batch safeNtt).2.2 ntt rfl
  change ntt.parent.input.length ≤ 3*b+1479753 at parent
  obtain ⟨pre,split,price⟩ := before_lookup child ctx.ntt.bundle roles w profile ctx.ntt.single single ctx.ntt.batch ntt.memory
  refine ⟨⟨pre,split,?_⟩,?_⟩
  · intro safe
    obtain ⟨count,volume⟩ := price safe
    change pre.length ≤ 5*linearProofBytes call.proof+585 at count
    change observationWork pre ≤ 180000*(ntt.parent.input.length+linearProofBytes call.proof+216129)+5*linearProofBytes call.proof at volume
    exact ⟨count.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5 size) 585),packet_volume _ _ _ _ parent size volume⟩
  · intro reached out returned
    have growth := lookup_parent child ctx.ntt.bundle roles w profile ctx.ntt.single single ctx.ntt.batch ntt.memory reached out returned
    change reached.linear.parent.input.length ≤ ntt.parent.input.length+linearProofBytes call.proof+215646 at growth
    omega

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost

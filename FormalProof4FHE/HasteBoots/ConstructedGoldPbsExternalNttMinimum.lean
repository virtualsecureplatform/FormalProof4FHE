module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttLoopCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttLoopCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRequestSize
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttLoopCost
open NativeGoldPbsNttLoop (Call Item Trace)
open NativeLookupRequestWire (Row rowCodec tableCodec)
open NativeGoldNttRelationWire (Shape Proof)
open ConstructedGoldPbsExternalPacketCodec (requestCodec)
open OracleProgram (run)
noncomputable section

private theorem rows_minimum (rows : List Row) (uniform : ∀ row ∈ rows, row.val.length = 1024) :
    rows.length*1024 ≤ (rows.flatMap rowCodec.encode).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rest ih =>
    have words := ConstructedGoldPbsExternalPacketCodec.words_length row.val
    rw [uniform row List.mem_cons_self] at words
    have head : 1024 ≤ (rowCodec.encode row).length := by
      change 1024 ≤ (_ ++ row.val.flatMap NativePrefixCodec.usize.encode).length
      rw [List.length_append]
      omega
    have tail := ih (fun r h => uniform r (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,Nat.succ_mul,List.flatMap_cons,List.length_append]
    rw [Nat.add_comm (rest.length*1024) 1024]
    exact Nat.add_le_add head tail

private theorem folded_minimum (s : Shape) (p : Proof) (poly : s.polynomialSize.val = 1024)
    (width : s.width.val = 4) (dimensions : NativeGoldNttRelationData.dimensions s p = true) :
    8192 ≤ ConstructedGoldPbsExternalNttChildCost.proofBytes p := by
  simp only [NativeGoldNttRelationData.dimensions,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at dimensions
  have count : (p.coefficients.val++p.evaluations.val).length = 8 := by
    rw [List.length_append,dimensions.1.1,dimensions.1.2,width]
  have bytes := rows_minimum _ (fun r h => (dimensions.2 r h).trans poly)
  rw [count,List.flatMap_append,List.length_append] at bytes
  change 8192 ≤ (tableCodec.encode p.coefficients ++ (tableCodec.encode p.evaluations ++ _)).length
  simp only [tableCodec,NativePrefixCodec.vector,List.length_append]
  omega

private theorem completed_tables {M : Type} {tables shape fieldFuel workerFuel w index items before result log}
    {choose : NativeGoldBatchPcsProgram.Scheduler M}
    (trace : Trace tables shape fieldFuel choose workerFuel w index items before result log)
    (poly : shape.polynomialSize.val = 1024) (width : shape.width.val = 4)
    (final : NativeGoldPbsNttLoop.Progress M) (done : result = .done final) :
    items.length*8192 ≤ (items.map size).sum := by
  induction trace with
  | done => exact Nat.zero_le _
  | stopped => contradiction
  | passed index item rest old after out ls result later ran advanced tail ih =>
    obtain ⟨work,completion,returned,_⟩ := NativeGoldPbsNttLoop.advance_spec _ _ _ _ advanced
    let ctx := (⟨index,item.1.1,item.1.2,item.2⟩ : Call).context tables shape fieldFuel workerFuel old.parent
    have facts := NativeGoldNttRelationProgram.initialized ctx choose old.memory w work completion ((congrArg Prod.fst ran).trans returned)
    have head := folded_minimum shape item.2 poly width (NativeGoldNttRelationData.check_spec _ _ _ facts.folded).1
    change 8192 ≤ size item at head
    have restSize := ih done
    simp only [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    rw [Nat.add_comm (rest.length*8192) 8192]
    exact Nat.add_le_add head restSize

theorem handoff_tables_minimum {M : Type} (ctx : ConstructedGoldClassicalNttEntry.Context NativeGoldRadixProgram.Proof M)
    (mem : M) (w : InputIndexedOracle.World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (shape : Shape) (final : NativeGoldPbsNttLoop.Progress M)
    (entered : (run (ConstructedGoldClassicalNttEntry.program ctx mem) w).run.1 = .verification prior shape (.done final)) :
    139264 ≤ (ctx.proof.payload.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length := by
  have orig := ConstructedGoldClassicalNttEntry.program_origin _ _ _ _ _ _ entered
  have geo := ConstructedGoldClassicalNttEntry.initialized_shape _ _ _ _ _ _ entered
  have counts := ConstructedGoldClassicalNttEntry.prefix_counts _ _ _ _ orig.1
  let items := ConstructedGoldClassicalNttEntry.items ctx
  have count : items.length = 17 := by simp only [items,ConstructedGoldClassicalNttEntry.items,
    NativeGoldPbsParameters.publicSources,List.length_zip,List.length_map,counts.1,counts.2.1,counts.2.2,Nat.min_self]
  have trace := NativeGoldPbsNttLoop.loop_trace ctx.runtime.tables shape ctx.runtime.fieldFuel ctx.batch ctx.runtime.workerFuel 0 items
    ⟨prior.progress.parent,prior.progress.memory,[]⟩ w
  have length := completed_tables trace geo.1 geo.2.1 final orig.2.2
  rw [count] at length
  exact length.trans (item_sum _ _)

/-- Successful transform verification checks 17 pairs of four 1,024-word
tables. Each word occupies at least one byte in the submitted proof. -/
theorem handoff_request_minimum {M : Type} (ctx : ConstructedGoldClassicalNttEntry.Context NativeGoldRadixProgram.Proof M)
    (p : ConstructedGoldPbsExternalSetup.Packet Unit) (mem : M) (w : InputIndexedOracle.World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (shape : Shape) (final : NativeGoldPbsNttLoop.Progress M)
    (payload : ctx.proof = p.proof)
    (entered : (run (ConstructedGoldClassicalNttEntry.program ctx mem) w).run.1 = .verification prior shape (.done final)) :
    139264 ≤ (requestCodec.encode p).length := by
  apply (handoff_tables_minimum ctx mem w prior shape final entered).trans
  rw [payload]
  simp only [requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,ConstructedGoldPbsExternalPacketCodec.headerCodec,
    NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,NativePrefixCodec.vector,List.length_append]
  omega

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttLoopCost

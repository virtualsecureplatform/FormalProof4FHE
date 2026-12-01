module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening
public import FormalProof4FHE.HasteBoots.OpeningReceiptProofSource
public import FormalProof4FHE.HasteBoots.LookupHelperClaimMeaning
@[expose] public section

/-! Actual successful lookup execution recovers each original helper receipt
and its native terminal construction, retaining raw point order, root ordinal,
opening, claimed helper words, scheduler memory and native acceptance. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperTerminals
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem point_list {A : Type} (values : List A) (fallback : A) (n : ℕ) (length : values.length = n) :
    List.ofFn (fun index : Fin n => values[index.val]?.getD fallback) = values := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using length.symm
  · intro index inside other
    simp only [List.getElem_ofFn,List.getElem?_eq_getElem other,Option.getD_some]

def Recovered {Memory : Type} (bundle : Bundle) (stage : Stage)
    (ctx : NativeGoldHelperVerification.Context (Vector Opening)) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (checked : NativeSharedLookupGuard.Checked) : Prop :=
  ∃ receipt : NativeGoldHelperVerification.Receipt Memory,
    lookup.helpers.receipts[checked.ordinal]? = some receipt ∧ receipt ∈ lookup.helpers.receipts ∧
    ctx.proof.roots.val[checked.ordinal]? = some receipt.call.root ∧
    ctx.proof.helperOpenings.val[checked.ordinal]? = some receipt.call.opening ∧
    ∃ terminal : ConstructedGoldNativeHelperOpening.Terminal bundle stage
        (NativeGoldHelperVerification.context ctx.tables ctx.helper ctx.fieldFuel receipt.before receipt.call),
      List.ofFn terminal.point = lookup.body.terminal.point ∧ terminal.value = checked.helper ∧
      NativeFieldWire.goldExtensionValue checked.sumClaim.expected = NativeFieldWire.goldExtensionValue terminal.value

theorem checked_terminal {Memory : Type} (bundle : Bundle) (stage : Stage)
    (ctx : NativeGoldHelperVerification.Context (Vector Opening))
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (sources : NativeSharedSourceClaims.Progress) (after : NativeDeferredBatchVerification.Progress Memory)
    (computed : (run (NativeGoldLookupVerification.program ctx single batch memory) world).run.1.phase =
      .batches lookup sources (.verification (.done after)))
    (same : ctx.helper = parameters bundle stage)
    (checked : NativeSharedLookupGuard.Checked) (member : checked ∈ lookup.body.terminal.checked) :
    Recovered bundle stage ctx lookup checked := by
  have helpers := OpeningReceiptProofSource.helper_execution ctx single batch memory world lookup sources after computed
  have original := NativeGoldHelperVerification.helpers_origin ctx single memory world lookup.body lookup.plan (.done lookup.helpers) helpers
  have native := LookupHelperClaimMeaning.native_body ctx single memory world lookup.body lookup.plan lookup.helpers helpers
  have geometry := NativeSharedLookupHelpers.completed_geometry NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
    ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world lookup.body native
  obtain ⟨receipt,atReceipt,receiptMember,query,values,root,opening,_,_⟩ :=
    LookupHelperClaimMeaning.checked_receipt ctx single memory world lookup.body lookup.plan lookup.helpers helpers checked member
  have length : lookup.body.terminal.point.length = (parameters bundle stage).numVariables.val := by
    rw [←same]
    exact geometry.2.1
  let point : Fin (parameters bundle stage).numVariables.val → NativeGoldExtensionArithmetic.Word :=
    fun index => lookup.body.terminal.point[index.val]?.getD NativeGoldLookup.zero
  have pointList : List.ofFn point = lookup.body.terminal.point := point_list _ _ _ length
  have packed := original.spec.packed
  rw [NativeGoldPcsWire.coefficientsQuery,NativeGoldCoefficientsQuery.coefficientsQuery_success _ _ geometry.1,Option.bind_some] at packed
  have converted : NativeGoldPcsWire.fromPairs
      (NativeGoldCoefficientsQuery.built (parameters bundle stage).width.val (List.ofFn point)).pairs = some receipt.call.query := by
    rw [pointList,←same,query]
    exact packed
  let terminal : ConstructedGoldNativeHelperOpening.Terminal bundle stage
      (NativeGoldHelperVerification.context ctx.tables ctx.helper ctx.fieldFuel receipt.before receipt.call) :=
    ⟨point,converted,checked.helper,values⟩
  refine ⟨receipt,atReceipt,receiptMember,root,opening,terminal,pointList,rfl,?_⟩
  exact SingleHelperNativeValue.matched_value _ _
    (LookupHelperClaimMeaning.checked_helper ctx single memory world lookup.body lookup.plan lookup.helpers helpers checked member).2

end
end FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperTerminals

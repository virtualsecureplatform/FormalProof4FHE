module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchBindingCost
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation
open ClassicalGoldRoleBundle (Bundle parameters)
open NativeGoldKeySwitchProgram (Context Product radixContext)
open NativeGoldPbsParameters (contextInput)
open ConstructedGoldPbsExternalKeySwitchBindingCost (Inputs)
open ConstructedGoldPbsExternalVerifier (observationWork)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

structure Sources (b : Bundle) (i : NativeGoldRadixBinding.Input) : Prop where
  digits : i.digits.val.length ≤ 13
  source : i.source.parameters = parameters b .finalInput
  borrow : i.borrow = parameters b .finalBorrows
  helper : i.helper = parameters b .finalHelper
  digit : ∀ s ∈ i.digits.val, s.parameters = parameters b .finalCoefficients
  bits : i.config.bits = 5
  logical : i.config.logicalLength.val = 2048

/-- Recover the radix roles and configuration from the product that the original
prefix actually returned, including the coefficient sources selected by take. -/
theorem reached_sources {M : Type} (b : Bundle) (ctx : Context) (i : Inputs b ctx.front.input)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (prod : Product M) (radix : NativeGoldRadixProgram.Context)
    (executed : (run (NativeGoldKeySwitchPrefix.program ctx.front single batch mem) w).run.1 = prod.outcome)
    (made : radixContext ctx prod = some radix) : Sources b radix.input := by
  have prefixRun := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch mem w prod.front prod.ntt prod.context _ executed
  have digits := (ConstructedGoldPbsExternalKeySwitchBindingCost.binding_growth b _ i _ _ _ prefixRun.bound).1
  obtain ⟨cfg,src,_,borrow,helper,taken,_,_⟩ := NativeGoldKeySwitchProgram.radixContext_spec _ _ _ made
  obtain ⟨length,len,same⟩ := Option.map_eq_some_iff.mp cfg
  have size := NativeGoldPbsValidation.checked_spec _ _ len
  refine ⟨?_,src.trans (i.roles 3),borrow.trans (i.roles 4),helper.trans (i.roles 5),?_,?_,?_⟩
  · rw [taken,List.length_take,digits]; exact Nat.min_le_left ..
  · intro s member
    rw [taken] at member
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take member)
    exact i.roles 0
  · rw [← same]; exact i.bits
  · rw [← same]; change length.val = 2048; rw [size,i.polynomial]

theorem binding_cost (b : Bundle) (ctx : NativeGoldRadixProgram.Context) (roles : Sources b ctx.input) (w : World) :
    let log := (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) w).run.2
    log.length ≤ 16 ∧ observationWork log ≤ 8208 := by
  have cost := ConstructedGoldPbsExternalRadixCost.binding_with_contexts ctx.input ctx.parent w (by
    intro s member
    rcases List.mem_cons.mp member with rfl | digit
    · rw [roles.source]; exact ConstructedGoldPbsSetupInputLengths.context_bytes b _
    · rw [roles.digit _ digit]; exact ConstructedGoldPbsSetupInputLengths.context_bytes b _)
    (roles.borrow ▸ ConstructedGoldPbsSetupInputLengths.context_bytes b _)
    (roles.helper ▸ ConstructedGoldPbsSetupInputLengths.context_bytes b _)
  have size := roles.digits
  exact ⟨cost.1.trans (by omega),cost.2.trans (by omega)⟩

/-- A successful radix assembly supplies fourteen borrow commitments, twenty-eight
linear sources and twenty-seven registry entries, with a bounded transcript. -/
theorem assembly_bounds (b : Bundle) (ctx : NativeGoldRadixProgram.Context) (roles : Sources b ctx.input) (w : World)
    (bound : NativeGoldRadixBinding.Bound)
    (ok : (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) w).run.1 = some bound)
    (roots : NativePrefixCodec.Vector NativeRootMessage.Digest) (a : NativeGoldRadixConstruction.Assembly)
    (built : NativeGoldRadixConstruction.assemble ctx.input bound roots = some a) :
    ctx.input.digits.val.length = 13 ∧ roots.val.length = 14 ∧ a.linear.val.length = 28 ∧
      a.registry.val.length = 27 ∧ bound.parent.input.length ≤ ctx.parent.input.length+2122 ∧
      a.parent.input.length ≤ ctx.parent.input.length+3088 := by
  have geometry := NativeGoldRadixBinding.geometry_spec _ _ (NativeGoldRadixBinding.binding_origin _ _ _ _ ok).1
  obtain ⟨valid,count,_,_⟩ := NativeGoldPbsDigits.count_spec _ _ _ _ geometry.1
  have bits := roles.bits
  have n : bound.geometry.digits.val = 13 := count.trans (by
    generalize ctx.input.config.bits = base at bits valid ⊢
    subst base
    change NativeGoldPbsDigits.loop 32 (by decide) (NativeFields.goldilocksModulus-1) = 13
    decide +kernel)
  obtain ⟨nr,borrows,linear,registry,parent⟩ := NativeGoldRadixConstruction.assemble_spec _ _ _ _ built
  have nd := geometry.2.1.trans n
  rw [n] at nr
  have growth := ConstructedGoldPbsExternalRadixCost.binding_source_growth _ _ _ _ ok
  rw [nd] at growth
  refine ⟨nd,nr,?_,?_,growth,?_⟩
  · simp only [linear,borrows,List.length_cons,List.length_append,NativeGoldPbsParameters.publicSources,List.length_map,nd,nr]
  · simp only [registry,borrows,List.length_append,NativeGoldPbsParameters.publicSources,List.length_map,nd,nr]
  · have wire := NativeGoldSetupFrameSize.roots_length roots
    have label : (NativeTranscript.utf8 "packed canonical decomposition borrow roots").length ≤ 44 := by decide +kernel
    rw [parent]
    simp only [NativeGoldRadixConstruction.borrowFrame,NativeTranscript.appendBytes,NativeTranscript.absorb,List.length_append,TranscriptFrame.encode_length]
    change bound.parent.input.length+(17+_+(NativeGoldPbsSetupWire.rootsCodec.encode roots).length) ≤ _
    omega

open ConstructedGoldPbsExternalRadixCost (LinearGeometry proofBytes)
open ConstructedGoldPbsExternalRetryRisk (Slow)

theorem linear_geometry (b : Bundle) (ctx : NativeGoldRadixProgram.Context) (roles : Sources b ctx.input) (w : World)
    (bound : NativeGoldRadixBinding.Bound) (ok : (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) w).run.1 = some bound)
    (a : NativeGoldRadixConstruction.Assembly) (built : NativeGoldRadixConstruction.assemble ctx.input bound ctx.proof.borrowRoots = some a)
    (rs : NativeGoldLinearWire.Relations) (formed : NativeGoldRadixConstruction.relations ctx.input.config = some rs) :
    LinearGeometry b (NativeGoldRadixProgram.linearContext ctx a rs) .finalInput 28 9 := by
  have counts := assembly_bounds b ctx roles w bound ok ctx.proof.borrowRoots a built
  have assembly := NativeGoldRadixConstruction.assemble_spec _ _ _ _ built
  have relations := NativeGoldRadixPrefixExtension.relations_size _ _ formed
  have geom := ClassicalGoldRoleBundle.stage_geometry b .finalInput
  refine ⟨counts.2.2.1.le,?_,relations.1,relations.2,geom.1,geom.2.1⟩
  change ∀ s ∈ a.linear.val, _
  rw [assembly.2.2.1,assembly.2.1]
  intro s member
  rcases List.mem_cons.mp member with rfl | rest
  · exact roles.source
  rcases List.mem_append.mp rest with digit | borrow
  · exact roles.digit s digit
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp borrow
  exact roles.borrow

private theorem linear_allowance (P B : ℕ) :
    172+(5*B+392) ≤ 5*B+564 ∧
      14364+9*(16*(P+9892+168)+310)+(275632*(P+B+233248)+5*B) ≤ 276000*(P+B+233249)+5*B := by
  constructor <;> omega

/-- All 28 linear openings share the nine-coordinate query sampled by this verifier.
The bound includes unsuccessful bindings, unfinished queries and partial openings. -/
theorem linear_cost {M : Type} (b : Bundle) (ctx : NativeGoldLinearProgram.Context) (g : LinearGeometry b ctx .finalInput 28 9)
    (w : World) (profile : (parameters b .finalInput).queries.val = 544)
    (single : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m v, (run (single p ws m) v).run.2 = []) (mem : M) :
    let log := (run (NativeGoldLinearProgram.program ctx single mem) w).run.2
    ¬Slow log w → log.length ≤ 5*proofBytes ctx+564 ∧ observationWork log ≤
      276000*(ctx.parent.input.length+proofBytes ctx+233249)+5*proofBytes ctx := by
  intro log safe
  obtain ⟨h,v⟩ := ConstructedGoldPbsExternalRadixCost.linear_program_budget ctx b .finalInput 28 9 g w profile single quiet mem safe
  let P := ctx.parent.input.length
  let B := proofBytes ctx
  change log.length ≤ 172+(5*B+392) at h
  change observationWork log ≤ 14364+9*(16*(P+9892+168)+310)+(275632*(P+B+233248)+5*B) at v
  exact ⟨h.trans (linear_allowance P B).1,v.trans (linear_allowance P B).2⟩

theorem linear_growth {M : Type} (b : Bundle) (ctx : NativeGoldLinearProgram.Context) (g : LinearGeometry b ctx .finalInput 28 9)
    (w : World) (profile : (parameters b .finalInput).queries.val = 544)
    (single : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m v, (run (single p ws m) v).run.2 = []) (mem : M)
    (work : NativeGoldLinearProgram.Prepared) (final : NativeGoldRelationOpenings.Progress M)
    (passed : (run (NativeGoldLinearProgram.program ctx single mem) w).run.1 = .verification work (.done final)) :
    final.parent.input.length ≤ ctx.parent.input.length+proofBytes ctx+233248 := by
  have origin := NativeGoldLinearProgram.program_origin _ _ _ _ _ _ passed
  exact (ConstructedGoldPbsExternalRadixCost.linear_openings_budget ctx b .finalInput 28 9 g profile work w
    origin.1 origin.2.1 origin.2.2.1 single quiet mem).1 final origin.2.2.2.2.2

open ConstructedGoldPbsExternalRadixCost (lookupLog linearProofBytes)

/-- The actual radix program up to its registered comparison lookup, including
stops during the original binding or any of the linear openings. -/
theorem before_lookup {M : Type} (b : Bundle) (ctx : NativeGoldRadixProgram.Context) (roles : Sources b ctx.input) (w : World)
    (profile : (parameters b .finalInput).queries.val = 544) (single : NativeGoldPcsProgram.Scheduler M)
    (quiet : ∀ p ws m v, (run (single p ws m) v).run.2 = []) (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M) :
    let full := (run (NativeGoldRadixProgram.program ctx single batch mem) w).run
    let B := linearProofBytes ctx.proof
    ∃ pre, full.2 = pre ++ lookupLog ctx single batch w full.1 ∧
      (¬Slow pre w → pre.length ≤ 5*B+580 ∧ observationWork pre ≤ 276000*(ctx.parent.input.length+B+236338)+5*B) := by
  let start := (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) w).run
  have paid := binding_cost b ctx roles w
  change start.2.length ≤ 16 ∧ observationWork start.2 ≤ 8208 at paid
  intro full B
  apply ConstructedGoldPbsExternalRadixCost.before_lookup_from_linear ctx w single batch mem
  · change start.2.length ≤ _ ∧ observationWork start.2 ≤ _; constructor <;> omega
  · intro bound a rs ready built formed _ linear safe
    have parent := (assembly_bounds b ctx roles w bound ready ctx.proof.borrowRoots a built).2.2.2.2.2
    have geom := linear_geometry b ctx roles w bound ready a built rs formed
    have price := linear_cost b _ geom w profile single quiet mem safe
    change linear.2.length ≤ 5*B+564 ∧ observationWork linear.2 ≤ 276000*(a.parent.input.length+B+233249)+5*B at price
    change start.2.length+linear.2.length ≤ _ ∧ observationWork start.2+observationWork linear.2 ≤ _
    constructor <;> omega

theorem lookup_parent {M : Type} (b : Bundle) (ctx : NativeGoldRadixProgram.Context) (roles : Sources b ctx.input) (w : World)
    (profile : (parameters b .finalInput).queries.val = 544) (single : NativeGoldPcsProgram.Scheduler M)
    (quiet : ∀ p ws m v, (run (single p ws m) v).run.2 = []) (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M)
    (reached : NativeGoldRadixProgram.Reached M) (lookup : NativeGoldLookupVerification.Outcome M)
    (ok : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached lookup) :
    reached.linear.parent.input.length ≤ ctx.parent.input.length+linearProofBytes ctx.proof+236336 := by
  have origin := NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ok
  have parent := (assembly_bounds b ctx roles w reached.bound origin.1 ctx.proof.borrowRoots reached.assembly origin.2.1).2.2.2.2.2
  have geom := linear_geometry b ctx roles w _ origin.1 _ origin.2.1 _ origin.2.2.1
  have growth := linear_growth b _ geom w profile single quiet mem _ _ origin.2.2.2.1
  change reached.linear.parent.input.length ≤ reached.assembly.parent.input.length+linearProofBytes ctx.proof+233248 at growth
  omega

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation

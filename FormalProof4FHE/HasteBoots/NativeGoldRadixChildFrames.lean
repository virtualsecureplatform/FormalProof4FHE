module
public import FormalProof4FHE.HasteBoots.NativeLookupChildCheckedFraming
public import FormalProof4FHE.HasteBoots.NativeGoldRadixProgram
@[expose] public section

/-! Original radix constructors determine lookup repetitions and registry
widths. Completed execution therefore frames its actual scalar child for
bounded trusted repetitions, without a table-bit or proof-byte certificate. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames
open NativeGoldRadixBinding (Config)
open NativeGoldRadixProgram (Context Reached Completed)
open NativeLookupRequestWire (Request)
open NativePrefixCodec (Vector)
open NativeLookupScalarCheckedFrames (repetitions)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem request_repetitions (config : Config) (digits limb : ℕ) (request : Request)
    (computed : NativeGoldRadixConstruction.request config digits limb = some request) :
    request.config.repetitions = config.repetitions := by
  obtain ⟨table,_,rest⟩ := Option.bind_eq_some_iff.mp computed
  split at rest
  · obtain ⟨digit,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨incoming,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨outgoing,_,same⟩ := Option.map_eq_some_iff.mp rest
    cases same
    rfl
  · cases rest

private theorem sum_repetitions (config : Config) (digits : ℕ) {limbs : List ℕ} {requests : List Request}
    (related : List.Forall₂ (fun limb request => NativeGoldRadixConstruction.request config digits limb = some request) limbs requests) :
    (requests.map (fun request => request.config.repetitions.val)).sum = limbs.length*config.repetitions.val := by
  induction related with
  | nil => simp
  | @cons limb request limbs requests computed tail ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,request_repetitions config digits limb request computed,ih,Nat.add_mul,Nat.one_mul]
      omega

theorem requests_repetitions (config : Config) (requests : Vector Request)
    (computed : NativeGoldRadixConstruction.requests config = some requests) :
    repetitions requests ≤ 64*config.repetitions.val := by
  obtain ⟨digits,countAt,_,related⟩ := NativeGoldRadixConstruction.requests_spec config requests computed
  have bound := (NativeGoldPbsDigits.count_spec _ _ _ _ countAt).choose_spec.2.2
  have same := sum_repetitions config digits.val related
  simp only [List.length_range] at same
  change (requests.val.map (fun request => request.config.repetitions.val)).sum ≤ _
  rw [same]
  exact Nat.mul_le_mul_right config.repetitions.val bound

theorem completed {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory) (after : Completed Memory)
    (executed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (finished : NativeGoldRadixProgram.completion result = some after)
    (budget : ctx.input.config.repetitions.val ≤ 2^14) (width : ctx.input.source.parameters.width.val ≤ 4) :
    NativeLookupChildCheckedFraming.FramedBody after.prepared.body := by
  have original := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result executed
  have bound := NativeGoldRadixBinding.binding_origin ctx.parent ctx.input world reached.bound original.1
  have geometry := NativeGoldRadixBinding.geometry_spec ctx.input reached.bound.geometry bound.1
  have digits := (NativeGoldPbsDigits.count_spec _ _ _ _ geometry.1).choose_spec.2.2
  have assembled := NativeGoldRadixConstruction.assemble_spec ctx.input reached.bound ctx.proof.borrowRoots reached.assembly original.2.1
  have count : reached.assembly.registry.val.length ≤ 2^21 := by
    rw [assembled.2.2.2.1,List.length_append,geometry.2.1,assembled.2.1]
    simp only [NativeGoldPbsParameters.publicSources,List.length_map]
    omega
  have widths : ∀ source ∈ reached.assembly.registry.val, source.parameters.width.val ≤ 4 := by
    intro source member
    rw [assembled.2.2.2.1] at member
    rcases List.mem_append.mp member with digit | borrow
    · rw [(geometry.2.2.2.2.2 _ digit).1]
      exact width
    · rw [assembled.2.1] at borrow
      obtain ⟨root,_,same⟩ := List.mem_map.mp borrow
      rw [← same]
      change ctx.input.borrow.width.val ≤ 4
      rw [geometry.2.2.2.1]
      exact width
  have requests := requests_repetitions ctx.input.config reached.requests original.2.2.2.2.1
  have requestBudget : repetitions reached.requests ≤ 2^20 := by omega
  have phase := (congrArg NativeGoldLookupVerification.Outcome.phase original.2.2.2.2.2).trans
    (NativeGoldRadixProgram.completion_spec result after finished)
  exact NativeLookupChildCheckedFraming.completed (NativeGoldRadixProgram.lookupContext ctx reached)
    single batch reached.linear.memory world after.prepared after.sources after.batches phase requestBudget count widths

end
end FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames

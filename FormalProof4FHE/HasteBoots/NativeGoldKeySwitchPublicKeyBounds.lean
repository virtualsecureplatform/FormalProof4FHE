module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram
@[expose] public section

/-! The original final preflight bounds the immutable public key's root
vector. This structural fact can bound its earlier serialization; it does
not put later source/parent metadata into an earlier observation history. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds
open InputIndexedOracle (World)
open OracleProgram (run)

theorem preflight (input : NativeGoldKeySwitchWire.Input) (world : World) (count : NativeUsizeMessage.Usize)
    (computed : (run (NativeGoldKeySwitchBinding.preflight input) world).run.1 = some count) :
    input.key.roots.val.length ≤ 64 := by
  have original := NativeGoldKeySwitchBinding.preflight_origin input world count computed
  have dimensions := of_decide_eq_true original.2.2.1
  have roots : input.key.roots.val.length = count.val := dimensions.2.2.2.1
  obtain ⟨cfg,_,counted,_,_,_⟩ := NativeGoldKeySwitchWire.digits_spec input.key.config count original.2.1
  have bounded := NativeGoldPbsDigits.count_spec cfg.bits cfg.logicalLength cfg.repetitions count counted
  rw [roots]
  exact bounded.choose_spec.2.2

theorem binding (parent : NativeTranscript.Transcript) (input : NativeGoldKeySwitchWire.Input) (world : World)
    (bound : NativeGoldKeySwitchBinding.Bound)
    (computed : (run (NativeGoldKeySwitchBinding.binding parent input) world).run.1 = some bound) :
    input.key.roots.val.length ≤ 64 := by
  obtain ⟨count,checked⟩ := (NativeGoldKeySwitchBinding.binding_origin parent input world bound computed).1
  exact preflight input world count checked

theorem completed {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result) :
    ctx.front.input.key.roots.val.length ≤ 64 := by
  have original := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result computed
  have first := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch memory world reached.product.front reached.product.ntt
    reached.product.context _ original.front
  exact binding ctx.front.parent ctx.front.input world reached.product.front.bound first.bound

end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds

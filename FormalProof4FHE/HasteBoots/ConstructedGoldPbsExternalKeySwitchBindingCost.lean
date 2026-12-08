module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsValidationCost
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsValidationCost
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchBindingCost
open NativeGoldKeySwitchWire (Input)
open NativeGoldKeySwitchBinding (Bound)
open ClassicalGoldRoleBundle (Bundle parameters)
open NativeGoldPbsParameters (retained contextInput)
open ConstructedGoldPbsValidationCost
open ConstructedGoldPbsExternalVerifier (observationWork)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

structure Inputs (b : Bundle) (input : Input) : Prop where
  roles : ∀ i : Fin 6, input.parameters i = retained b ⟨11+i.val,by have := i.isLt; omega⟩
  polynomial : input.key.config.n.val = 1024
  lwe : input.key.config.lwe.val = 728
  bits : input.key.config.bits = 5

/-- The deployed final key switch takes the six original final roles in order. -/
theorem native_inputs {M : Type} (call : ConstructedGoldClassicalStandardEntry.Context M)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) :
    Inputs call.bundle (ConstructedGoldClassicalKeySwitchEntry.nativeContext (ConstructedGoldClassicalStandardEntry.original call) prior).front.input :=
  ⟨fun _ => rfl,rfl,rfl,rfl⟩

theorem input_role (b : Bundle) (input : Input) (i : Inputs b input) :
    input.parameters 3 = parameters b .finalInput := i.roles 3

theorem context_small (b : Bundle) (input : Input) (i : Inputs b input) (ix : Fin 6) :
    (contextInput (input.parameters ix)).length ≤ 512 := by
  rw [i.roles]
  exact role_small b _

private theorem preflight_cost (b : Bundle) (input : Input) (i : Inputs b input) :
    Fits (NativeGoldKeySwitchBinding.preflight input) 7 := by
  have tasks := tasks_fit (NativeGoldKeySwitchWire.tasks input) (by
    intro t member
    obtain ⟨ix,_,rfl⟩ := List.mem_map.mp member
    exact context_small b input i ix)
  change Fits _ 5 at tasks
  unfold NativeGoldKeySwitchBinding.preflight
  apply bind_fits (n := 2) tasks
  intro checked
  split
  · cases NativeGoldKeySwitchWire.digits input.key.config with
    | none => exact pure_fits _ _
    | some digits =>
      dsimp only; split
      · have key := public_key_fits b ⟨13,by decide⟩ input.key.context input.key.roots
        have role : input.parameters 2 = retained b 13 := i.roles 2
        rw [role]
        apply bind_fits (n := 1) key
        intro found
        cases found with
        | none => exact pure_fits _ _
        | some _ =>
          apply bind_fits (n := 0) (context_fits _ (context_small b input i 5))
          intro _; exact pure_fits _ _
      · exact pure_fits _ _
  · exact pure_fits _ _

/-- The five geometry contexts, key, helper and six original binding contexts
cost at most thirteen observations on every return, including early rejection. -/
theorem binding_cost (b : Bundle) (input : Input) (i : Inputs b input) (parent : NativeTranscript.Transcript) (w : World) :
    let log := (run (NativeGoldKeySwitchBinding.binding parent input) w).run.2
    log.length ≤ 13 ∧ observationWork log ≤ 6669 := by
  suffices paid : Fits (NativeGoldKeySwitchBinding.binding parent input) 13 from paid w
  unfold NativeGoldKeySwitchBinding.binding
  apply bind_fits (n := 6) (preflight_cost b input i)
  intro valid
  cases valid with
  | none => exact pure_fits _ _
  | some _ =>
    cases NativeGoldKeySwitchWire.digits input.key.config with
    | none => exact pure_fits _ _
    | some digits =>
      dsimp only; split
      · have collected := collect_fits (List.ofFn input.parameters) (by
          intro p member
          obtain ⟨ix,rfl⟩ := List.mem_ofFn.mp member
          exact context_small b input i ix)
        rw [List.length_ofFn] at collected
        apply bind_fits (n := 0) collected
        intro contexts
        cases contexts with
        | none => exact pure_fits _ _
        | some _ => dsimp only; split <;> exact pure_fits _ _
      · exact pure_fits _ _

theorem binding_growth (b : Bundle) (input : Input) (i : Inputs b input) (parent : NativeTranscript.Transcript) (w : World)
    (bound : Bound) (ok : (run (NativeGoldKeySwitchBinding.binding parent input) w).run.1 = some bound) :
    bound.digits.val = 13 ∧ bound.parent.input.length ≤ parent.input.length+28356 := by
  have orig := NativeGoldKeySwitchBinding.binding_origin _ _ _ _ ok
  obtain ⟨cfg,_,done,bits,_,_⟩ := NativeGoldKeySwitchWire.digits_spec _ _ orig.2.1
  obtain ⟨valid,count,_,_⟩ := NativeGoldPbsDigits.count_spec _ _ _ _ done
  have same := bits.trans i.bits
  have num : bound.digits.val = 13 := count.trans (by
    generalize cfg.bits = base at same valid ⊢
    subst base
    change NativeGoldPbsDigits.loop 32 (by decide) (NativeFields.goldilocksModulus-1) = 13
    decide +kernel)
  have sizes := NativeGoldKeySwitchBindingFrames.checked_counts _ _ _ _ ok
  have payload := NativeGoldKeySwitchBindingFrames.payload_length input bound.contexts
  rw [i.polynomial,i.lwe,num] at sizes
  refine ⟨num,?_⟩
  rw [orig.2.2.2.2]
  simp only [NativeGoldKeySwitchBinding.append,NativeGoldKeySwitchBinding.shared,NativeTranscript.appendBytes,
    NativeTranscript.absorb,List.length_append,TranscriptFrame.encode_length,List.length_nil]
  have : (NativeTranscript.utf8 "packed canonical backend original key switch v1").length = 47 := by decide +kernel
  have : (NativeTranscript.utf8 "canonical shared-comparison final key switch v1").length = 47 := by decide +kernel
  omega

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchBindingCost

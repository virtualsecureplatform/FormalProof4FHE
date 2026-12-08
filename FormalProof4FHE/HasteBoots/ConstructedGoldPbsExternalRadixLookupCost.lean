module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixWireCost
import all FormalProof4FHE.HasteBoots.NativeFinalReconstructionBudget
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
open NativeSharedLookupParent (Oracle gather contexts frame step loop preflight)
open NativeGoldPbsParameters (contextInput)
open NativeGoldBlockCode (Stored)
open NativeLookupRequestWire (Request)
open NativeTranscript (Transcript)
open NativePrefixCodec (Vector)
open NativeFinalReconstructionBudget (gold_registered_lookup_prepare_log_budget gold_registered_lookup_prepare_parent_growth
  gold_radix_lookup_request_arity gold_radix_lookup_request_origin)
open ConstructedGoldPbsExternalVerifier (observationWork)
open InputIndexedOracle (World)
open OracleProgram (Program run bind)
noncomputable section

/-- Each context hash costs at most 513 units with these prepared role headers. -/
private def shortInputs {A : Type} (p : Program A) (w : World) : Prop :=
  let history := (run p w).run.2
  observationWork history ≤ 513*history.length

private theorem pure_short {A : Type} (a : A) (w : World) : shortInputs (.pure a) w := Nat.le_refl 0
private theorem bind_short {A B : Type} (p : Program A) (f : A → Program B) (w : World)
    (first : shortInputs p w) (rest : ∀ a, shortInputs (f a) w) : shortInputs (bind p f) w := by
  obtain last := rest (run p w).run.1
  simp only [shortInputs,OracleProgram.run_bind,ObservationReplay.run_bind,List.length_append,join,Nat.mul_add] at *
  exact Nat.add_le_add first last

private def Short (reg : List (Oracle Stored)) := ∀ s ∈ reg, (contextInput s.parameters).length ≤ 512

private theorem contexts_short (reg : List (Oracle Stored)) (small : Short reg) (w : World) :
    shortInputs (contexts NativeGoldBlockCode.description.row reg) w := by
  obtain ⟨len,cost⟩ := ConstructedGoldPbsExternalHadamardCost.context_cost reg w small
  dsimp only [shortInputs]
  rw [len]
  exact cost

private theorem gathered_short (reg : List (Oracle Stored)) (small : Short reg) (slots : List ℕ)
    (selected : List (Oracle Stored)) (ok : gather reg slots = some selected) : Short selected := by
  induction slots generalizing selected with
  | nil => cases ok; exact fun _ h => False.elim (List.not_mem_nil h)
  | cons i rest ih =>
    obtain ⟨s,atIndex,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,chosen,eq⟩ := Option.map_eq_some_iff.mp next
    subst selected
    intro item mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact small _ (List.mem_of_getElem? atIndex)
    · exact ih tail chosen item later

private theorem prepare_short (reg : Vector (Oracle Stored)) (helper : NativeBrakedownContext.Parameters Stored)
    (t : Transcript) (jobs : Vector Request) (w : World) (small : Short reg.val)
    (hh : (contextInput helper).length ≤ 512) :
    shortInputs (NativeRegisteredLookup.prepare NativeGoldBlockCode.description.row reg helper t jobs) w := by
  let row := NativeGoldBlockCode.description.row
  have context : shortInputs (NativeBrakedownContext.context row helper) w := by
    simp only [shortInputs,row,NativeGoldPbsParameters.context_exact]
    change 1+((contextInput helper).length+0) ≤ 513*1
    omega
  have framed (sources : List (Oracle Stored)) (src : Short sources) (parent : Transcript) (job : Request) :
      shortInputs (frame row helper sources parent job) w := by
    apply bind_short _ _ w (contexts_short sources src w)
    intro keys
    cases keys with
    | none => exact pure_short _ _
    | some value =>
      apply bind_short _ _ w context
      intro digest
      cases digest with
      | none => exact pure_short _ _
      | some digest => dsimp only; split <;> exact pure_short _ _
  have steps (state : NativeSharedLookupPreflight.State) (parent : Transcript) (job : Request) :
      shortInputs (step row reg.val helper state parent job) w := by
    unfold step
    split
    · exact pure_short _ _
    · rename_i selected found
      split
      · exact pure_short _ _
      · apply bind_short _ _ w (framed selected (gathered_short reg.val small _ selected found) parent job)
        intro result
        cases result with
        | none => exact pure_short _ _
        | some next =>
          dsimp only
          split
          · split <;> exact pure_short _ _
          · exact pure_short _ _
  have iter (entries : List Request) (state : NativeSharedLookupPreflight.State) (parent : Transcript) :
      shortInputs (loop row reg.val helper state parent entries) w := by
    induction entries generalizing state parent with
    | nil => exact pure_short _ _
    | cons job rest ih =>
      apply bind_short _ _ w (steps state parent job)
      rintro ⟨next,status⟩
      cases status with
      | none => exact pure_short _ _
      | some s => exact ih s next
  have checked : shortInputs (preflight row reg.val helper t jobs) w := by
    unfold preflight
    split
    · apply bind_short _ _ w (iter _ _ _)
      rintro ⟨_,_⟩
      exact pure_short _ _
    · exact pure_short _ _
  apply bind_short _ _ w checked
  rintro ⟨parent,geometry⟩
  cases geometry with
  | none => exact pure_short _ _
  | some g =>
    apply bind_short _ _ w
    · unfold NativeSourceRegistry.startRegistry
      split
      · exact pure_short _ _
      · apply bind_short _ _ w (contexts_short reg.val small w)
        intro keys
        cases keys with
        | none => exact pure_short _ _
        | some xs => dsimp only; split <;> exact pure_short _ _
    · intro registered
      cases registered <;> exact pure_short _ _

private theorem comparison_counts {M : Type} (ctx : NativeGoldRadixProgram.Context) (b : ClassicalGoldRoleBundle.Bundle)
    (roles : Sources b ctx.input) (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out) :
    reached.requests.val.length ≤ 8 ∧ reached.assembly.registry.val.length ≤ 17 := by
  have origin := NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ran
  have bound := NativeGoldRadixBinding.binding_origin _ _ _ _ origin.1
  have geom := NativeGoldRadixBinding.geometry_spec _ _ bound.1
  have a := NativeGoldRadixConstruction.assemble_spec _ _ _ _ origin.2.1
  have generated := origin.2.2.2.2.1
  obtain ⟨d,found,num,_⟩ := NativeGoldRadixConstruction.requests_spec _ _ generated
  rw [geom.1] at found
  cases Option.some.inj found
  have digits := roles.digits
  have jobsLen : reached.requests.val.length ≤ 8 := num.le.trans (geom.2.1 ▸ digits)
  have registry : reached.assembly.registry.val.length ≤ 17 := by
    rw [a.2.2.2.1,List.length_append,a.2.1]
    simp only [NativeGoldPbsParameters.publicSources,List.length_map]
    omega
  exact ⟨jobsLen,registry⟩

/-- Registered preparation for a reached radix lookup hashes at most three
sources and one helper per request, then the original seventeen registry slots. -/
theorem comparison_prepare_cost {M : Type} (ctx : NativeGoldRadixProgram.Context) (b : ClassicalGoldRoleBundle.Bundle)
    (roles : Sources b ctx.input) (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out) :
    let log := (run (NativeRegisteredLookup.prepare NativeGoldBlockCode.description.row reached.assembly.registry
      ctx.input.helper reached.linear.parent reached.requests) w).run.2
    log.length ≤ 49 ∧ observationWork log ≤ 25137 := by
  intro log
  have origin := NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ran
  have a := NativeGoldRadixConstruction.assemble_spec _ _ _ _ origin.2.1
  let jobs := reached.requests
  have generated := origin.2.2.2.2.1
  obtain ⟨jobsLen,registry⟩ := comparison_counts ctx b roles single batch mem w reached out ran
  have small : Short reached.assembly.registry.val := by
    have assembly := (assembly_bounds b ctx.input roles ctx.parent w reached.bound origin.1 _ _ origin.2.1).2.2.2
    intro s member
    apply assembly
    rw [a.2.2.1,←a.2.2.2.1]
    exact List.mem_cons_of_mem _ member
  have helper : (contextInput ctx.input.helper).length ≤ 512 := roles.helper ▸ ConstructedGoldPbsSetupInputLengths.context_bytes b .helper
  have counted := (gold_registered_lookup_prepare_log_budget reached.assembly.registry ctx.input.helper reached.linear.parent jobs w 3
    (gold_radix_lookup_request_arity _ _ generated)).1
  change log.length ≤ reached.requests.val.length*4+reached.assembly.registry.val.length at counted
  have ratio := prepare_short reached.assembly.registry ctx.input.helper reached.linear.parent jobs w small helper
  change observationWork log ≤ 513*log.length at ratio
  exact ⟨by omega,by omega⟩

private theorem comparison_row_bytes (bound digit inc : ℕ) (small : digit < 256) (bit : inc = 0 ∨ inc = 1) :
    (NativeLookupRequestWire.rowCodec.encode (NativeGoldRadixConstruction.row bound digit inc)).length ≤ 6 := by
  have val := NativePrimeRequest.goldWord_exact digit (small.trans (by decide : 256 < NativeFields.goldilocksModulus))
  have word : (NativeUsizeMessage.encode (NativePrimeRequest.goldWord digit)).length ≤ 3 := by
    unfold NativeUsizeMessage.encode
    split
    · change 1 ≤ 3; decide
    · rw [ite_eq_left (by omega : (NativePrimeRequest.goldWord digit).val < 2^16)]
      simp only [List.length_cons,TranscriptFrame.littleEndian_length,Nat.le_refl]
  rcases bit with rfl | rfl <;> unfold NativeGoldRadixConstruction.row <;> split <;>
    change (NativeUsizeMessage.encode 3 ++ (NativeUsizeMessage.encode (NativePrimeRequest.goldWord digit) ++ _)).length ≤ 6 <;>
    simp only [List.length_append] <;> change 1+((NativeUsizeMessage.encode (NativePrimeRequest.goldWord digit)).length+2) ≤ 6 <;> omega

private theorem comparison_request_bytes (config : NativeGoldRadixBinding.Config) (jobs : Vector Request)
    (ok : NativeGoldRadixConstruction.requests config = some jobs) (bits : config.bits.val = 8)
    (job : Request) (member : job ∈ jobs.val) :
    (NativeLookupRequestWire.configCodec.encode job.config).length ≤ 3099 ∧
    (NativeLookupRequestWire.requestCodec.encode job).length ≤ 3135 := by
  obtain ⟨limb,rows,slots⟩ := gold_radix_lookup_request_origin _ _ ok job member
  have r : NativeGoldPbsDigits.radix config.bits = 256 := by unfold NativeGoldPbsDigits.radix; rw [bits]; decide
  have count : job.config.table.val.length = 512 := by rw [rows,NativeGoldRadixConstruction.tableRows_length,r]
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeLookupRequestWire.rowCodec.encode job.config.table.val 6 (by
    intro row h
    rw [rows] at h
    obtain ⟨digit,hit,which⟩ := List.mem_flatMap.mp h
    have small := List.mem_range.mp hit
    rw [r] at small
    simp only [List.mem_cons,List.not_mem_nil,or_false] at which
    rcases which with rfl | rfl
    · exact comparison_row_bytes _ digit 0 small (Or.inl rfl)
    · exact comparison_row_bytes _ digit 1 small (Or.inr rfl))
  rw [count] at body
  have header := NativeUsizeMessage.encode_length ⟨job.config.table.val.length,job.config.table.property⟩
  have table : (NativeLookupRequestWire.tableCodec.encode job.config.table).length ≤ 3081 := by
    change (NativeUsizeMessage.encode _ ++ job.config.table.val.flatMap NativeLookupRequestWire.rowCodec.encode).length ≤ _
    rw [List.length_append]; omega
  have configSize : (NativeLookupRequestWire.configCodec.encode job.config).length ≤ 3099 := by
    have a := NativeUsizeMessage.encode_length job.config.logicalLength
    have b := NativeUsizeMessage.encode_length job.config.repetitions
    rw [NativeLookupRequestWire.config_encode]
    simp only [List.length_append]; omega
  have indices := CheckedPcsMetadataSize.row_length job.sourceSlots
  rw [slots] at indices
  refine ⟨configSize,?_⟩
  change (NativeLookupRequestWire.configCodec.encode job.config ++ NativeLookupRequestWire.rowCodec.encode job.sourceSlots).length ≤ _
  rw [List.length_append]; omega

/-- The eight concrete comparison-table frames and source registry enter
the lookup transcript before any field draws. This holds on partial preparations. -/
theorem comparison_prepare_growth {M : Type} (ctx : NativeGoldRadixProgram.Context) (bundle : ClassicalGoldRoleBundle.Bundle)
    (roles : Sources bundle ctx.input) (bits : ctx.input.config.bits.val = 8)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out) :
    let parent := reached.linear.parent
    let prepared := (run (NativeRegisteredLookup.prepare NativeGoldBlockCode.description.row reached.assembly.registry
      ctx.input.helper parent reached.requests) w).run.1.1
    prepared.input.length ≤ parent.input.length+57433 := by
  intro parent prepared
  have origin := NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ran
  have generated := origin.2.2.2.2.1
  obtain ⟨jobsLen,registry⟩ := comparison_counts ctx bundle roles single batch mem w reached out ran
  have sizes := comparison_request_bytes _ _ generated bits
  have bytes := CheckedPcsMetadataSize.flatMap_length_le NativeLookupRequestWire.requestCodec.encode reached.requests.val 3135
    (fun req mem => (sizes req mem).2)
  have hdr := NativeUsizeMessage.encode_length ⟨reached.requests.val.length,reached.requests.property⟩
  have wire : (NativeLookupRequestWire.requestsCodec.encode reached.requests).length ≤ 25089 := by
    change (NativeUsizeMessage.encode _ ++ reached.requests.val.flatMap NativeLookupRequestWire.requestCodec.encode).length ≤ _
    rw [List.length_append]; omega
  have growth := gold_registered_lookup_prepare_parent_growth reached.assembly.registry ctx.input.helper parent reached.requests w 3 3099
    (fun req member => ⟨gold_radix_lookup_request_arity _ _ generated req member,(sizes req member).1⟩)
  change prepared.input.length ≤ parent.input.length + _ + 256 + reached.requests.val.length*3739 + 128*reached.assembly.registry.val.length at growth
  omega

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost

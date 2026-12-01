module
public import FormalProof4FHE.HasteBoots.ResolvedContextTargets
public import FormalProof4FHE.HasteBoots.GoldContextInput
@[expose] public section

/-! A resolved context's original parameter preimage was hashed before the
actual first read, outside the existing late-context event. This includes
contexts inherited from compatible parent metadata. The current output is
not itself a hash and cannot supply the missing preimage retroactively. -/
namespace FormalProof4FHE.HasteBoots.ContextAtResolvedRead
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeCanonicalLookupWire (Source)
open InputIndexedOracle (Input World)
open OracleProgram (Program run runPrefix)
noncomputable section

theorem observed_or_bad {A : Type} (program : Program A) (world : World) (input : Input)
    (first : ProgramFirstStreamRead.First program world input)
    (parameters : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) (key : Source)
    (computed : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameters) world).run.1 = some key.1)
    (full : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameters) world).run.2.Sublist (run program world).run.2)
    (resolved : key ∈ ProgramSourceReadCut.sourceKeys (runPrefix first.position program world).run.2 input) :
    (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameters) world).run.2.Sublist
      (runPrefix first.position program world).run.2 ∨ ProgramContextTarget.Bad program world := by
  have named := ResolvedContextTargets.named_after_read (runPrefix first.position program world).run.2 input first.offset
    (InputIndexedOracle.bytes world input first.offset first.count) key resolved
  have next := ContextAtFirstRead.next_log first
  rw [←next] at named
  rcases ProgramContextTarget.context_observed_or_bad program world (first.position+1) parameters key.1 computed full named with observed | bad
  · left
    rw [GoldContextCollision.context_run] at observed ⊢
    have member := List.singleton_sublist.mp observed
    rw [next,List.mem_append,List.mem_singleton] at member
    rcases member with earlier | impossible
    · exact List.singleton_sublist.mpr earlier
    · cases impossible
  · exact Or.inr bad

theorem cached (parameters : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) (world : World)
    (history : List Observation) (truthful : ObservationReplay.Agrees world history) (digest : Digest)
    (computed : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameters) world).run.1 = some digest)
    (observed : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameters) world).run.2.Sublist history) :
    (JointHashCache.project history).cache (GoldContextInput.bytes parameters) = some digest := by
  have context := NativeBrakedownContext.context_success NativeGoldBlockCode.description.row parameters
    (GoldContextInput.bytes parameters) (GoldContextInput.input_eq parameters) world
  have digestAt : InputIndexedOracle.sha512 world (GoldContextInput.bytes parameters) = digest := by
    have result := congrArg Prod.fst context
    exact Option.some.inj (result.symm.trans computed)
  have member : .hash (GoldContextInput.bytes parameters) (List.ofFn digest) ∈ history := by
    apply observed.subset
    rw [context,digestAt]
    exact List.mem_cons_self
  have valid := JointHashCache.project_valid world history truthful
  have known : GoldContextInput.bytes parameters ∈ (JointHashCache.project history).keys := by
    rw [JointHashCache.project_keys,List.mem_toFinset,JointHashCache.mem_hashInputs]
    exact ⟨_,member⟩
  obtain ⟨answer,answerAt⟩ := (valid.1.mem_keys_iff _).mp known
  rw [valid.2 _ _ answerAt,digestAt] at answerAt
  exact answerAt

theorem cached_or_bad {A : Type} (program : Program A) (world : World) (input : Input)
    (first : ProgramFirstStreamRead.First program world input)
    (parameters : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) (key : Source)
    (computed : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameters) world).run.1 = some key.1)
    (full : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameters) world).run.2.Sublist (run program world).run.2)
    (resolved : key ∈ ProgramSourceReadCut.sourceKeys (runPrefix first.position program world).run.2 input) :
    (JointHashCache.project (runPrefix first.position program world).run.2).cache (GoldContextInput.bytes parameters) = some key.1 ∨
      ProgramContextTarget.Bad program world := by
  rcases observed_or_bad program world input first parameters key computed full resolved with observed | bad
  · exact Or.inl (cached parameters world _ ((OracleProgram.prefix_replay first.position program).truthful world) key.1 computed observed)
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ContextAtResolvedRead

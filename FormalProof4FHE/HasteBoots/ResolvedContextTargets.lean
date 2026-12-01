module
public import FormalProof4FHE.HasteBoots.ProgramSourceReadCut
@[expose] public section

/-! Every context in causally reconstructed source metadata was named in
an actual earlier input. Resolution may additionally name contexts in the
current input. This invariant permits all compatible inherited parents;
it assumes neither authenticated ancestry nor an observed hash preimage. -/
namespace FormalProof4FHE.HasteBoots.ResolvedContextTargets
open NativeTranscript (Observation)
open NativeParentLedger (State Parent)
open NativeCanonicalLookupWire (Source)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input)
open NativeParentCoverage (observationInput)
open ContextDigestTargets (targets fromInput)
noncomputable section

structure Named (history : List Observation) (state : State) : Prop where
  sources : ∀ parent ∈ state.parents, ∀ key ∈ parent.sources, key.1 ∈ targets history
  helpers : ∀ parent ∈ state.parents, ∀ context ∈ parent.helpers, context ∈ targets history

theorem mono {before after : List Observation} {state : State} (named : Named before state)
    (included : before.Sublist after) : Named after state :=
  ⟨fun parent member key source => ContextDigestTargets.mono _ _ included (named.sources parent member key source),
   fun parent member context helper => ContextDigestTargets.mono _ _ included (named.helpers parent member context helper)⟩

private theorem parent_mem (state : State) (cache : NativeShakeCache.Cache) (input : Input) (parent : Parent)
    (active : parent ∈ NativeParentLedger.active state cache input) : parent ∈ state.parents := by
  unfold NativeParentLedger.active at active
  split at active
  · cases active
  · exact (List.mem_filter.mp active).1

theorem resolved {history : List Observation} {state : State} (named : Named history state)
    (cache : NativeShakeCache.Cache) (input : Input) (key : Source)
    (member : key ∈ NativeParentLedger.resolve state cache input) :
    key.1 ∈ targets history ∨ key.1 ∈ fromInput input := by
  rcases List.mem_append.mp member with direct | inherited
  · right
    exact List.mem_append_left _ (List.mem_map.mpr ⟨key,direct,rfl⟩)
  · obtain ⟨parent,active,source⟩ := List.mem_flatMap.mp inherited
    have present := parent_mem state cache input parent active
    rcases List.mem_append.mp source with old | helper
    · exact Or.inl (named.sources parent present key old)
    · obtain ⟨context,helperMember,pair⟩ := List.mem_flatMap.mp helper
      obtain ⟨root,_,same⟩ := List.mem_map.mp pair
      cases same
      exact Or.inl (named.helpers parent present context helperMember)

theorem contexts {history : List Observation} {state : State} (named : Named history state)
    (cache : NativeShakeCache.Cache) (input : Input) (context : Digest)
    (member : context ∈ NativeParentLedger.contexts state cache input) :
    context ∈ targets history ∨ context ∈ fromInput input := by
  rcases List.mem_append.mp member with direct | inherited
  · exact Or.inr (List.mem_append_right _ direct)
  · obtain ⟨parent,active,helper⟩ := List.mem_flatMap.mp inherited
    exact Or.inl (named.helpers parent (parent_mem state cache input parent active) context helper)

private theorem named_next (history : List Observation) (entry : Observation) (context : Digest)
    (named : context ∈ targets history ∨ context ∈ fromInput (observationInput entry)) :
    context ∈ targets (history++[entry]) := by
  rcases named with old | current
  · exact ContextDigestTargets.mono _ _ (List.sublist_append_left _ _) old
  · exact ContextDigestTargets.named _ entry (List.mem_append_right _ List.mem_cons_self) context current

theorem discover {history : List Observation} {state : State} (named : Named history state)
    (cache : NativeShakeCache.Cache) (entry : Observation) :
    Named (history++[entry]) (NativeParentLedger.discover state cache (observationInput entry)) := by
  unfold NativeParentLedger.discover
  split
  · exact mono named (List.sublist_append_left _ _)
  · constructor
    · intro parent member key source
      rcases List.mem_cons.mp member with rfl | old
      · exact named_next history entry key.1 (resolved named cache _ key source)
      · exact named_next history entry key.1 (Or.inl (named.sources parent old key source))
    · intro parent member context helper
      rcases List.mem_cons.mp member with rfl | old
      · exact named_next history entry context (contexts named cache _ context helper)
      · exact named_next history entry context (Or.inl (named.helpers parent old context helper))

theorem record {history : List Observation} (state : State × NativeShakeCache.Cache)
    (named : Named history state.1) (entry : Observation) :
    Named (history++[entry]) (NativeParentHistory.record state entry).1 := by
  have next := discover named state.2 entry
  constructor
  · intro parent member key source
    rw [NativeParentCoverage.record_parents] at member
    exact next.sources parent member key source
  · intro parent member context helper
    rw [NativeParentCoverage.record_parents] at member
    exact next.helpers parent member context helper

theorem fold (before after : List Observation) (state : State × NativeShakeCache.Cache)
    (named : Named before state.1) :
    Named (before++after) (after.foldl NativeParentHistory.record state).1 := by
  induction after generalizing before state with
  | nil => simpa only [List.append_nil,List.foldl_nil] using named
  | cons entry rest ih =>
      simpa only [List.foldl_cons,List.append_assoc,List.singleton_append] using
        ih (before++[entry]) _ (record state named entry)

theorem history_named (history : List Observation) :
    Named history (history.foldl NativeParentHistory.record (NativeParentLedger.empty,NativeShakeCache.empty)).1 := by
  have initial : Named [] NativeParentLedger.empty :=
    ⟨(by intro parent member; cases member),(by intro parent member; cases member)⟩
  simpa only [List.nil_append] using fold [] history _ initial

theorem sourceKeys_named (history : List Observation) (input : Input) (key : Source)
    (member : key ∈ ProgramSourceReadCut.sourceKeys history input) :
    key.1 ∈ targets history ∨ key.1 ∈ fromInput input :=
  resolved (history_named history) _ input key member

theorem named_after_read (history : List Observation) (input : Input) (offset : ℕ) (values : Input) (key : Source)
    (member : key ∈ ProgramSourceReadCut.sourceKeys history input) :
    key.1 ∈ targets (history++[.output input offset values]) :=
  named_next history (.output input offset values) key.1 (sourceKeys_named history input key member)

end
end FormalProof4FHE.HasteBoots.ResolvedContextTargets

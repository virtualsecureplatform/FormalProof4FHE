module
public import FormalProof4FHE.HasteBoots.NativeRootExtensionMentions
@[expose] public section

/-! Appending valid frames preserves the original parent quote and every
source resolved against one fixed old ledger/cache. This does not discover
future parents or backdate metadata; all compatible old parents are retained. -/
namespace FormalProof4FHE.HasteBoots.NativeParentResolutionExtension
open NativeTranscript (Transcript)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)
open NativeRootMessage (Digest)
open NativeCanonicalLookupWire (Source)
noncomputable section

theorem quote {before after : Transcript} (extension : Extends before after) (seed : Digest)
    (quoted : NativeChildSeedView.quote before.input = some seed) :
    NativeChildSeedView.quote after.input = some seed := by
  obtain ⟨frames,frame,decoded,selected,_,_,_⟩ := NativeChildSeedView.quote_sound before.input seed quoted
  obtain ⟨suffix,later⟩ := extension.frames frames decoded
  have inside : 5 < frames.length := (List.getElem?_eq_some_iff.mp selected).1
  unfold NativeChildSeedView.quote at quoted ⊢
  rw [decoded,Option.bind_some] at quoted
  rw [later,Option.bind_some,List.getElem?_append_left inside]
  exact quoted

theorem active (state : NativeParentLedger.State) (cache : NativeShakeCache.Cache)
    {before after : Transcript} (extension : Extends before after) :
    (NativeParentLedger.active state cache before.input).Sublist (NativeParentLedger.active state cache after.input) := by
  unfold NativeParentLedger.active
  cases quoted : NativeChildSeedView.quote before.input with
  | none => exact List.nil_sublist _
  | some seed =>
      rw [quote extension seed quoted]

theorem roots {before after : Transcript} (framed : Framed before) (extension : Extends before after) :
    (NativeParentLedger.roots before.input).Sublist (NativeParentLedger.roots after.input) := by
  obtain ⟨frames,bytes,valid⟩ := framed
  have decoded : TranscriptFrame.decodeAll before.input = some frames := by
    rw [bytes]
    exact TranscriptFrame.decodeAll_encodeMany frames valid
  exact extension.roots frames decoded

theorem resolved (state : NativeParentLedger.State) (cache : NativeShakeCache.Cache)
    {before after : Transcript} (framed : Framed before) (extension : Extends before after) (key : Source)
    (member : key ∈ NativeParentLedger.resolve state cache before.input) :
    key ∈ NativeParentLedger.resolve state cache after.input := by
  rcases List.mem_append.mp member with direct | inherited
  · exact List.mem_append_left _ ((NativeRootExtensionMentions.direct framed extension).subset direct)
  · obtain ⟨parent,present,source⟩ := List.mem_flatMap.mp inherited
    have later := (active state cache extension).subset present
    rcases List.mem_append.mp source with old | helper
    · exact NativeParentLedger.resolve_source state cache after.input parent later key old
    · obtain ⟨context,helperMember,pair⟩ := List.mem_flatMap.mp helper
      obtain ⟨root,rootMember,same⟩ := List.mem_map.mp pair
      cases same
      exact NativeParentLedger.resolve_helper state cache after.input parent later context root helperMember
        ((roots framed extension).subset rootMember)

end
end FormalProof4FHE.HasteBoots.NativeParentResolutionExtension

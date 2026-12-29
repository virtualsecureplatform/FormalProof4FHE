module
public import FormalProof4FHE.HasteBoots.HayateProfileHeader

@[expose] public section
/-!
# Executable recognition of the typed parent header

Recognition compares the complete serialized header. Equality
determines the blowup and initial digest, as witnessed by
the decoded frames.
-/
namespace FormalProof4FHE.HasteBoots.HayateProfileRecognition

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open TranscriptFrame (Frame Valid lengthLimit decodeAll encodeMany)
open HayateProfileHeader (start header frames)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
set_option maxHeartbeats 2500000
set_option maxRecDepth 26000

theorem valid (p : Protocol16BlowupProfile) (d : Digest) : ∀ f ∈ header p d, Valid f := by
  intro f mem
  simp only [header,HayateParent.header,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · unfold Valid; decide +kernel
  · unfold Valid; decide +kernel
  · exact ⟨by change (NativeTranscript.utf8 "trusted profile").length < lengthLimit
              decide +kernel,by rw [List.length_ofFn]; decide⟩
  · unfold Valid; decide +kernel
  · unfold Valid; decide +kernel
  · unfold Valid; decide +kernel
  · unfold Valid; decide +kernel
  · unfold Valid; decide +kernel
  cases p <;> unfold Valid <;> decide +kernel

theorem decoded (p : Protocol16BlowupProfile) (d : Digest) :
    decodeAll (start p d).input = some (header p d) :=
  (TranscriptFrame.decodeAll_eq_some_iff _ _).mpr ⟨valid p d,frames p d⟩

theorem unique {p q : Protocol16BlowupProfile} {d e : Digest}
    (same : (start p d).input = (start q e).input) : p = q ∧ d = e := by
  have h := decoded p d
  rw [same,decoded] at h
  have eq := Option.some.inj h
  exact HayateProfileHeader.unique (xs := header p d) (List.prefix_refl _) (by rw [eq])

def profiles : List Protocol16BlowupProfile := [.b2_unitCol,.b4_unitCol,.b8_unitCol]

def identify (d : Digest) (bytes : Input) : Option Protocol16BlowupProfile :=
  profiles.find? fun p => (start p d).input == bytes

theorem recognized (p : Protocol16BlowupProfile) (d : Digest) (bytes : Input) :
    identify d bytes = some p ↔ (start p d).input = bytes := by
  unfold identify
  constructor
  · intro h
    have hit := List.find?_some h
    exact eq_of_beq hit
  intro ok
  generalize hx : profiles.find? _ = v
  cases v with
  | none =>
    have miss := List.find?_eq_none.mp hx p (by cases p <;> simp [profiles])
    exact (miss (beq_iff_eq.mpr ok)).elim
  | some q =>
    have hit := List.find?_some hx
    have eq : (start q d).input = bytes := eq_of_beq hit
    exact congrArg some (unique (eq.trans ok.symm)).1

end FormalProof4FHE.HasteBoots.HayateProfileRecognition

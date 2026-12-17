module
public import FormalProof4FHE.HasteBoots.WhirHonestParentReuse
public import FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire
import all Init.Data.String.Defs

@[expose] public section
/-! Parse the complete auxiliary fork input, including the canonical finish tuple. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDecoderParent
open InputIndexedOracle NativeTranscript
open WhirAuxFork (Parent Finish)
open NativeRootMessage (Digest)
open TranscriptFrame (Frame Valid decodeAll)
open NativePrefixCodec (Codec product usize)
open NativeByteCodec (digest)
section

def tuple : Codec Finish :=
  product usize (product usize (product usize (product digest (product digest (product digest digest)))))

local instance (f : Frame) : Decidable (Valid f) := by unfold Valid; infer_instance

def pull (l : List Frame) : Option Parent :=
  match l.reverse with
  | _ :: _ :: f :: rev =>
    if h : ∀ t ∈ rev.reverse, Valid t then
      (NativeExactCodec.read tuple f.message).map fun x => ⟨rev.reverse,h,x⟩
    else none
  | _ => none

def bytes (pr : Digest) (a : Parent) : Input :=
  let tr := appendBytes ⟨TranscriptFrame.encodeMany a.prior,pr⟩
    (utf8 "HasteBoots AuxZkBatch finish v1") (tuple.encode a.fields)
  requestInput (absorb tr 6 (utf8 "HasteBoots AuxZkBatch classical child v1")
    (utf8 "AuxZkBatch")) (utf8 "classical child seed") 64

def parse (pr : Digest) (x : Input) : Option Parent := do
  let a ← (decodeAll x).bind pull
  if bytes pr a = x then some a else none

theorem roundtrip (pr : Digest) (a : Parent) :
    parse pr (WhirAuxFork.key pr a) = some a := by
  have h := WhirAuxFork.parsed pr a
  unfold NativeParentInputView.parseParent at h
  obtain ⟨l,hl,m⟩ := Option.bind_eq_some_iff.mp h
  split at m
  · have eq := Option.some.inj m
    subst l
    have seen : pull (NativeForkAncestry.seedFrames (a.prior ++ [WhirAuxFork.finish a.fields]) WhirAuxFork.label WhirAuxFork.context) = some a := by
      simp only [pull,NativeForkAncestry.seedFrames,List.reverse_append,List.reverse_cons,
        List.reverse_nil,List.nil_append,List.cons_append,List.reverse_reverse]
      change (if h : ∀ t ∈ a.prior, Valid t then
        (NativeExactCodec.read tuple (tuple.encode a.fields)).map (fun v => (⟨a.prior,h,v⟩ : Parent))
        else none) = some a
      rw [dite_eq_left a.valid,NativeExactCodec.read_encode]
      rfl
    simp only [parse,hl,Option.bind_some,seen,Option.bind_eq_bind]
    exact ite_eq_left (show bytes pr a = WhirAuxFork.key pr a from rfl)
  · cases m

theorem exact (pr : Digest) (x : Input) (a : Parent) :
    parse pr x = some a ↔ WhirAuxFork.key pr a = x := by
  refine ⟨fun h => ?_,fun h => h ▸ roundtrip pr a⟩
  obtain ⟨b,_,hb⟩ := Option.bind_eq_some_iff.mp h
  split at hb
  · cases Option.some.inj hb
    exact ‹bytes pr a = x›
  · cases hb

end
end FormalProof4FHE.HasteBoots.WhirHonestDecoderParent

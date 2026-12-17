module
public import FormalProof4FHE.HasteBoots.WhirHonestDecoderParent
public import FormalProof4FHE.HasteBoots.WhirProofBytes
import all Init.Data.String.Defs

@[expose] public section
/-! Protocol 13 Virtual-NTT binding in Rust tuple order. The evaluation roots from version 12 are absent. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDecoderWire
open InputIndexedOracle NativeTranscript
open TranscriptFrame (Frame)
open NativeGoldPbsSetupWire (Setup Statement bitsCodec setupCodec statementFields rootsCodec)
open NativePrefixCodec (Codec product usize)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (GoldWord)
open WhirAuxFork (Parent)
section

abbrev Roots := NativePrefixCodec.Vector Digest
abbrev Words := NativePrefixCodec.Vector GoldWord
abbrev Sources := Roots × Roots × Roots × Words
abbrev Body := Statement × Sources

/-- Goldilocks uses a fixed eight-byte array, even for small residues. -/
def wordsCodec : Codec Words := NativePrefixCodec.vector WhirProofBytes.word

def statementCodec : Codec Statement :=
  let w := WhirProofBytes.word
  NativePrefixCodec.transport
    (product wordsCodec (product w (product wordsCodec (product w (product wordsCodec w)))))
    statementFields.symm

def codec : Codec Body :=
  product statementCodec (product rootsCodec (product rootsCodec (product rootsCodec wordsCodec)))

def domain := utf8 "HasteBoots complete classical-profile binary NAND PBS v13 LogUp-GKR"
def marker : Frame := ⟨1,utf8 "HasteBoots Virtual-NTT Role-0 v2",[]⟩

structure Header where
  preamble : List Frame
  setup : Setup
  contexts : Roots
  count : contexts.val.length = 17
  digits : ℕ

variable (h : Header)

def front := h.preamble ++ [marker]

def fixed := bitsCodec.encode 13 ++ usize.encode 4 ++ setupCodec.encode h.setup ++
  rootsCodec.encode h.contexts

def frame (x : Body) : Frame := ⟨1,domain,fixed h ++ codec.encode x⟩

def sizes (x : Body) := x.2.1.val.length = 2 * h.digits + 1 ∧ x.2.2.1.val.length = 2 ∧
  x.2.2.2.1.val.length = 4 ∧ x.2.2.2.2.val.length = 2 * h.setup.config.n.val

instance (x : Body) : Decidable (sizes h x) := by unfold sizes; infer_instance

def extract (l : List Frame) : Option Body := do
  let f ← l[(front h).length]?
  let x ← NativeExactCodec.read codec (f.message.drop (fixed h).length)
  if l.take (front h).length = front h ∧ f = frame h x ∧ sizes h x then some x else none

theorem recover (x : Body) (tail : List Frame) (ok : sizes h x) :
    extract h (front h ++ frame h x :: tail) = some x := by
  have atIndex : (front h ++ frame h x :: tail)[(front h).length]? = some (frame h x) := by
    simp
  unfold extract
  rw [atIndex]
  simp only [Option.bind_eq_bind,Option.bind_some]
  have msg : (frame h x).message.drop (fixed h).length = codec.encode x := by
    simp [frame]
  rw [msg,NativeExactCodec.read_encode]
  simp [ok]

theorem origin (l : List Frame) (x : Body) (hit : extract h l = some x) :
    sizes h x ∧ ∃ tail, l = front h ++ frame h x :: tail := by
  obtain ⟨f,hf,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨y,_,hy⟩ := Option.bind_eq_some_iff.mp rest
  split at hy
  · rename_i ok
    cases Option.some.inj hy
    obtain ⟨pre,rfl,good⟩ := ok
    refine ⟨good,l.drop ((front h).length+1),?_⟩
    calc
      l = l.take (front h).length ++ l.drop (front h).length := (List.take_append_drop _ _).symm
      _ = _ := by rw [pre,List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hf).choose,
        (List.getElem?_eq_some_iff.mp hf).choose_spec]
  · cases hy

end
end FormalProof4FHE.HasteBoots.WhirHonestDecoderWire

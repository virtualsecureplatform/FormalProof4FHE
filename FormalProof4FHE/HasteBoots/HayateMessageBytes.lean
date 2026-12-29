module
public import FormalProof4FHE.HasteBoots.HayateChecked
public import FormalProof4FHE.HasteBoots.WhirProofBytes
import all Init.Data.String.Defs

@[expose] public section
/-!
# PQ128 proof messages in the transcript

In bincode standard format, the length six of a sequence takes
one byte. WHE1 uses a different encoding. Fixed arrays and
struct fields use no length prefix. Each base field coefficient
is an arbitrary eight-byte little-endian word and may be lazy.
-/
namespace FormalProof4FHE.HasteBoots.HayateMessageBytes

open InputIndexedOracle (Input Byte)
open NativeTranscript (utf8)
open TranscriptFrame (Frame decodeAll)
open NativePrefixCodec (Codec usize fixed product readCount)
open NativeUsizeMessage (Usize)
open NativeExactCodec (read)
open WhirMultiProof (Raw raw array baseValue)
open WhirProofBytes (word)
open HayateLeaves (Sextic decode)
open HayateGoldSix (K basis)
open HayateProfiles (Tape)
open HayateHistory (Page)
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

variable {A B : Type} {n : ℕ}

abbrev tuple := @HayateFixedBytes.tuple A

def extension : Codec Sextic := fixed word 6 (by decide)
def pair := product extension extension
def cubic := tuple extension 4
def quadratic := tuple extension 3
def final := fixed extension 64 (by decide)
def evaluations (n : ℕ) (fits : n < 2^64) := fixed pair n fits

theorem sextic (s : Sextic) : extension.encode s = 6 :: array raw s := by
  change usize.encode ⟨(List.ofFn s).length,_⟩ ++ array raw s = _
  have h : (⟨(List.ofFn s).length,by simp⟩ : Usize) = ⟨6,by decide⟩ :=
    Fin.ext List.length_ofFn
  rw [h]
  rfl

theorem length (s : Sextic) : (extension.encode s).length = 49 := by
  rw [sextic,List.length_cons,WhirMultiProof.array_len _ WhirMultiProof.raw_len]

theorem shape (p : Fin n → Sextic) :
    ((tuple extension n).encode p).length = n*49 := WhirMultiProof.array_len _ length p

theorem polynomial (p : Fin 4 → Sextic) :
    cubic.encode p = extension.encode (p 0) ++ (extension.encode (p 1) ++
      (extension.encode (p 2) ++ extension.encode (p 3))) := by
  simp [cubic,tuple,HayateFixedBytes.tuple,array]

theorem whir (p : Fin 3 → Sextic) :
    quadratic.encode p = extension.encode (p 0) ++
      (extension.encode (p 1) ++ extension.encode (p 2)) := by
  simp [quadratic,tuple,HayateFixedBytes.tuple,array]

theorem exact (c : Codec A) (data : Input) (f : A → B) (b : B) :
    (read c data).map f = some b ↔ ∃ a, c.encode a = data ∧ f a = b := by
  simp only [Option.map_eq_some_iff,NativeExactCodec.read_iff]

theorem coordinates (data : Input) (x : K) :
    (read extension data).map decode = some x ↔
      ∃ s : Sextic, data = 6 :: array raw s ∧ ∀ i, basis.equivFun x i = baseValue (s i) := by
  rw [exact]
  constructor
  · rintro ⟨s,rfl,rfl⟩
    exact ⟨s,sextic s,HayateLeaves.coordinates s⟩
  rintro ⟨s,rfl,h⟩
  refine ⟨s,sextic s,basis.equivFun.injective ?_⟩
  exact funext fun i => (HayateLeaves.coordinates s i).trans (h i).symm

end FormalProof4FHE.HasteBoots.HayateMessageBytes

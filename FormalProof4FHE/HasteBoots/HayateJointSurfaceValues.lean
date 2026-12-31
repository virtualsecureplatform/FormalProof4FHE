module
public import FormalProof4FHE.HasteBoots.HayateRustCalls
public import FormalProof4FHE.HasteBoots.HayateJointVectors

@[expose] public section
/-! Injective typed values for every field of a projected proof. The same unsigned words include noncanonical representatives in authentication and physical claims. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open NativeRootMessage (Digest)
open WhirProofBytes (Vec)
open Wire (Sextic)
open Vectors (Descriptors Authentication Opening Proof)
set_option maxHeartbeats 2200000
set_option maxRecDepth 28000
set_option exponentiation.threshold 1024

variable {α β : Type} {n : ℕ}

namespace Values
open Wire.Replay

def word (x : Fin n) : Value α := .word x.val
def digest (x : Digest) : Value α := .bytes ((List.ofFn x).map Fin.val)
def scalar (x : Sextic) : Value α := .fields ((List.ofFn x).map word)
def pair (x : Sextic × Sextic) : Value α := .fields [scalar x.1,scalar x.2]
def vec (f : β → Value α) (x : Vec β) : Value α := .fields (x.val.map f)

theorem word_injective : Function.Injective (word (α := α) (n := n)) :=
  fun _ _ h => Fin.ext (Value.word.inj h)

theorem digest_injective : Function.Injective (digest (α := α)) :=
  fun _ _ h => List.ofFn_injective
    ((List.map_injective_iff.mpr Fin.val_injective) (Value.bytes.inj h))

theorem scalar_injective : Function.Injective (scalar (α := α)) :=
  fun _ _ h => List.ofFn_injective
    ((List.map_injective_iff.mpr word_injective) (Value.fields.inj h))

theorem pair_injective : Function.Injective (pair (α := α)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ eq
  simpa [pair,scalar_injective.eq_iff] using eq

theorem vec_injective {f : β → Value α} (hf : Function.Injective f) :
    Function.Injective (vec f) :=
  fun _ _ h => Subtype.ext ((List.map_injective_iff.mpr hf) (Value.fields.inj h))

theorem vec_length (f : β → Value α) (x : Vec β) : (vec f x).len = x.val.length := by
  simp [vec,Value.len]

def directory (x : Descriptors) : Value α :=
  .fields [vec digest x.trees,vec word x.slots,vec word x.sizes]

/-- `Opening.path` is a one-field `MerkleMultiProof` struct. -/
def base (x : Opening) : Value α := .fields [vec word x.symbols,.fields [vec digest x.siblings]]

def extension (x : Rust.Round) : Value α :=
  .fields [vec scalar x.answers,vec pair x.polys,base ⟨x.symbols,x.siblings⟩]

def authentication (x : Authentication) : Value α :=
  .fields [vec scalar x.answers,vec base x.base,vec digest x.roots,vec extension x.extensions,
    vec scalar x.finalTable]

def physical (x : Vectors.Physical) : Value α := vec (vec (vec (vec word))) x

def opening (x : Proof) : Value α :=
  .fields [directory x.directory,physical x.physical,vec pair x.rounds,vec scalar x.targets,
    authentication x.authentication]

theorem directory_injective : Function.Injective (directory (α := α)) := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
  simpa [directory,(vec_injective digest_injective).eq_iff,(vec_injective word_injective).eq_iff]
    using h

theorem base_injective : Function.Injective (base (α := α)) := by
  rintro ⟨a,b⟩ ⟨x,y⟩ h
  simpa [base,(vec_injective digest_injective).eq_iff,(vec_injective word_injective).eq_iff]
    using h

theorem extension_injective : Function.Injective (extension (α := α)) := by
  rintro ⟨a,b,c,d⟩ ⟨x,y,z,t⟩ h
  simpa [extension,base,(vec_injective digest_injective).eq_iff,(vec_injective word_injective).eq_iff,
    (vec_injective scalar_injective).eq_iff,(vec_injective pair_injective).eq_iff] using h

theorem authentication_injective : Function.Injective (authentication (α := α)) := by
  rintro ⟨a,b,c,d,e⟩ ⟨x,y,z,t,u⟩ h
  simpa [authentication,(vec_injective digest_injective).eq_iff,(vec_injective base_injective).eq_iff,
    (vec_injective scalar_injective).eq_iff,(vec_injective extension_injective).eq_iff] using h

theorem physical_injective : Function.Injective (physical (α := α)) :=
  vec_injective (vec_injective (vec_injective (vec_injective word_injective)))

theorem opening_injective : Function.Injective (opening (α := α)) := by
  rintro ⟨a,b,c,d,e⟩ ⟨x,y,z,t,u⟩ h
  simpa [opening,directory_injective.eq_iff,physical_injective.eq_iff,
    (vec_injective pair_injective).eq_iff,(vec_injective scalar_injective).eq_iff,
    authentication_injective.eq_iff] using h

theorem opening_read {x y : Proof}
    (eq : opening (α := α) x = opening y) :
    Vectors.parse (Vectors.codec.encode x) = some y := by
  rw [opening_injective eq,Vectors.roundtrip]

end Values

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

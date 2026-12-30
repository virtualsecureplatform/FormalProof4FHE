module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordColumn
public import FormalProof4FHE.HasteBoots.HayateSwitchSlices

@[expose] public section
/-! A submitted limb may be any u64. Rust pack calls value on each
limb, so the byte representation uses the canonical word even when
the in-memory word was lazy. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024


open Wire Wire.Replay
open WhirMultiProof (Raw raw baseValue)
open HayateGoldSix (K)

namespace Serialize


theorem value (x : Raw) : Words.source.value x = (Rust.canonical x).val := by
  rw [Words.source_eq,Rust.subtract]
  rfl

theorem value_eq : Words.source.value = fun x => (Rust.canonical x).val := funext value

def bytes (xs : List Raw) := (xs.map Rust.canonical).flatMap raw

theorem cons (x : Raw) (xs : List Raw) :
    bytes (x::xs) = raw (Rust.canonical x) ++ bytes xs := rfl

def lift (x : Sextic) : Sextic := Rust.canonical ∘ x

theorem lift_eq (x : Sextic) : lift x = sextic (Wire.value x) := (Rust.coordinates x).symm

theorem coeffs (x : Sextic) : bytes (List.ofFn x) = Wire.pack (lift x) := by
  rw [bytes,List.map_ofFn]
  rfl

theorem extension (x : K) : bytes (List.ofFn (sextic x)) = Wire.pack (sextic x) := by
  rw [coeffs,lift_eq,value_sextic]

theorem word_eq : word = Rust.canonical := rfl

def opening (x : Rust.Round) : Sparse := ⟨x.symbols.val,x.siblings.val⟩

def normalize (op : Sparse) : Sparse := ⟨op.symbols.map Rust.canonical,op.siblings⟩

theorem opening_eq (x : Rust.Round) : normalize (opening x) = x.opening := rfl

end Serialize
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

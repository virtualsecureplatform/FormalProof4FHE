module
public import FormalProof4FHE.HasteBoots.HayateSwitchShakeScalar
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightBlock

@[expose] public section
/-! Initial streaming hash state and the scalar hash_block path with the exact recorded query. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Weight
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open NativeTranscript (utf8)
open NativeRootMessage (payload)
open WhirMultiProof (Raw raw)


def feed (m : Logged) (p : ℕ) (v : V) : Option (V × Logged) := do
  let .custom (.hash buf) := m.slots p | none
  let b ← asBytes v
  let out ← Shake.append buf b
  pure (.absent,m.write p (hash out))

def output (H : Hash) (m : Logged) (p : ℕ) : Option (V × Logged) := do
  let .custom (.hash key) := m.slots p | none
  let (d,next,log) ← Shake.finish H key
  pure (digest d,{m.write p (hash next) with state := m.state ++ log})

def headerVM : Machine Data Log :=
  ⟨globals,fun id vs m =>
    match id,vs with
    | 15,[] => Shake.start.map fun b => (hash b,m)
    | 17,[.ptr p,v] => feed m p v
    | 8,[.word n] => some (bytes (littleEndian 8 n),m)
    | 19,[.vector n f] => some (.iter n f 0,m)
    | 20,[.ptr p] => moveNext m p
    | _,_ => none⟩

def header (n : ℕ) := Code.eval headerVM Code.weightHeader 23 [.word n] []

theorem header_eq (n : ℕ) : header n = some (hash (Wire.header n),[]) := by
  rfl

def scalarVM (H : Hash) (write : ℕ → Values → Bytes → Option Bytes) : Machine Data Log :=
  ⟨globals,fun id vs m =>
    match id,vs with
    | 14,[] => some (bytes [],m)
    | 0,[.word i,.custom (.elements xs),.ptr p] => do
      let .custom (.bytes buf) := m.slots p | none
      let b ← write i xs buf
      some (.absent,m.write p (bytes b))
    | 15,[] => Shake.start.map fun b => (hash b,m)
    | 16,[v] => some (v,m)
    | 17,[.ptr p,v] => feed m p v
    | 18,[.ptr p] => output H m p
    | _,_ => none⟩

def encoded (i : ℕ) (xs : Values) (_ : Bytes) := some (Wire.block i xs)

theorem encode_spec : encode = encoded :=
  funext fun _ => funext fun _ => funext fun _ => encode_eq _ _ _

def scalar (H : Hash) (i : ℕ) (xs : Values) :=
  Code.eval (scalarVM H encode) Code.weightHash 8 [.word i,elems xs] []

theorem scalar_eq (H : Hash) (i : ℕ) (xs : Values) :
    scalar H i xs = some (digest (H (Wire.block i xs)),[Wire.block i xs]) := by
  rw [scalar,encode_spec]
  rfl

end Weight

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

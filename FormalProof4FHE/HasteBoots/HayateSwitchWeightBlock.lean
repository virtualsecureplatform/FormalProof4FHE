module
public import FormalProof4FHE.HasteBoots.HayateSwitchFieldArray
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightPack

@[expose] public section
/-! Run clear, domain separation, little-endian index and length, then canonicalize the six limbs of each raw sextic. -/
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


def byte : V → Byte
  | .word n => Fin.ofNat 256 n
  | _ => 0

def asBytes : V → Option Bytes
  | .custom (.bytes xs) => some xs
  | .vector n get => some (List.ofFn fun i : Fin n => byte (get i.val))
  | _ => none

def encoder (append : Bytes → List Raw → Option Bytes) : Machine Data Unit :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 6,[.ptr p] => some (.absent,m.write p (bytes []))
    | 7,[.ptr p,v] => do
      let .custom (.bytes buf) := m.slots p | none
      let b ← asBytes v
      pure (.absent,m.write p (bytes (buf ++ b)))
    | 8,[.word n] => some (bytes (littleEndian 8 n),m)
    | 9,[.custom (.elements ys)] => some (.word ys.length,m)
    | 10,[v] => some (v,m)
    | 11,[.ptr p] =>
      match m.slots p with
      | .custom (.elements []) => some (.absent,m)
      | .custom (.elements (x::ys)) => some (.present (.custom (.element x)),m.write p (elems ys))
      | _ => none
    | 12,[.custom (.element x)] => (FieldArray.view (.custom (.limbs (List.ofFn x)))).map (·,m)
    | 13,[.custom (.limbs ys),.ptr p] => do
      let .custom (.bytes buf) := m.slots p | none
      let zs ← append buf ys
      pure (.absent,m.write p (bytes zs))
    | _,_ => none⟩

def concatenated (buf : Bytes) (ys : List Raw) := some (buf ++ Serialize.bytes ys)
theorem pack_spec : pack = concatenated :=
  funext fun _ => funext fun _ => pack_eq _ _

def blockKey (i : ℕ) (xs : Values) := Wire.block i (xs.map Serialize.lift)

def filling (buf : Bytes) (xs : Values) : Live Data :=
  [(3,Code.borrow Code.weightBlock),(30,elems xs),(Code.weightBlock.locals.length,bytes buf)]

theorem append_loop (buf : Bytes) (xs : Values) :
    Code.Ensures (encoder concatenated) Code.weightBlock 17 (5*xs.length+2)
      (filling buf xs) () (some (.absent,bytes (buf ++ Wire.fields (xs.map Serialize.lift)),())) := by
  induction xs generalizing buf with
  | nil =>
    rw [List.map_nil,Wire.fields,List.flatMap_nil,List.append_nil]
    intro b
    rfl
  | cons x xs ih =>
    have eq : Wire.fields ((x::xs).map Serialize.lift) =
        Serialize.bytes (List.ofFn x) ++ Wire.fields (xs.map Serialize.lift) := by
      rw [Serialize.coeffs]
      rfl
    rw [eq,← List.append_assoc,List.length_cons,
      show 5*(xs.length+1)+2 = 5+(5*xs.length+2) by omega]
    intro b
    exact (ih (buf ++ Serialize.bytes (List.ofFn x))).advance 5 ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def encode (i : ℕ) (xs : Values) (old : Bytes) : Option Bytes := do
  let (_,.custom (.bytes ys),_) ← Code.mutate (encoder pack) Code.weightBlock (9+(5*xs.length+2))
    [.word i,elems xs,Code.borrow Code.weightBlock] (bytes old) () | none
  pure ys

theorem encode_eq (i : ℕ) (xs : Values) (old : Bytes) :
    encode i xs old = some (blockKey i xs) := by
  let buf := utf8 "hayate/prs/weight-block/v2" ++ littleEndian 8 i ++ littleEndian 8 xs.length
  have run : Code.mutate (encoder concatenated) Code.weightBlock (9+(5*xs.length+2))
      [.word i,elems xs,Code.borrow Code.weightBlock] (bytes old) () =
      some (.absent,bytes (blockKey i xs),()) := by
    rw [blockKey,Wire.block,List.length_map]
    exact (append_loop buf xs).advance 9 ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [encode,pack_spec,run]
  rfl

end Weight

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

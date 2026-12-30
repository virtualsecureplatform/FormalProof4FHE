module
public import FormalProof4FHE.HasteBoots.HayateSwitchShakeScalar
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeBorrow
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeTape
public import FormalProof4FHE.HasteBoots.HayateSwitchCursor
public import FormalProof4FHE.HasteBoots.HayateSwitchFrames

@[expose] public section
/-! The hash adapter appends the bytes of each update and records
the exact input on output_reset. The next state is read from the
caller's borrowed tape after executing the final assignment. -/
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

namespace Transcript
open InputIndexedOracle (Byte Input)
open WhirMultiProof (Raw raw array)
open TranscriptFrame (littleEndian sized)
open NativeTranscript (utf8)


inductive Data where
  | bytes (xs : Bytes)
  | digest (d : Digest)
  | hash (xs : Bytes)
  | elements (xs : List K)
  | limbs (xs : List Raw)
  | element (v : K)
  | limb (v : Raw)
  | reader (key : Bytes)
  | xof (key : Bytes)

abbrev Val := Cell Data

def byte : Val → Byte
  | .word n => Fin.ofNat 256 n
  | _ => 0

def asBytes : Val → Option Bytes
  | .custom (.bytes xs) => some xs
  | .vector n get => some (List.ofFn fun i : Fin n => byte (get i.val))
  | _ => none

def digestRef (d : Digest) : Option Val := (Shake.view d).map fun b => .custom (.bytes b)

def hashCall (H : Hash) : Calls Data Cursor := fun id xs m =>
  match id,xs with
  | 86,[] => Shake.start.map fun b => (.custom (.hash b),m)
  | 29,[.custom (.digest d)] => (digestRef d).map (·,m)
  | 87,[.ptr p,v] => do
    let .custom (.hash buf) := m.slots p | none
    let b ← asBytes v
    let out ← Shake.append buf b
    pure (.empty,m.write p (.custom (.hash out)))
  | 88,[v] => (asBytes v).map fun b => (.word b.length,m)
  | 89,[.word n] => some (.custom (.bytes (littleEndian 8 n)),m)
  | 90,[.ptr p] =>
    match m.slots p with
    | .custom (.hash key) => (Shake.finish H key).map fun (d,next,log) =>
        (.custom (.digest d),{m.write p (.custom (.hash next)) with state := m.state.record log})
    | _ => none
  | _,_ => none

def receiver (d : Digest) : Val := .pair (.custom (.digest d)) .empty

def extract (v : Val) (s : Cursor) : Option Cursor :=
  match v.field 0 with
  | .custom (.digest d) => some {s with state := d}
  | _ => none

def bind (H : Hash) (s : Cursor) (tag : ℕ) (xs : Bytes) : Option Cursor := do
  let (_,v,t) ← Code.mutate ⟨Code.sexticGlobal,hashCall H⟩ Code.bind 10
    [Code.borrow Code.bind,.word tag,.custom (.bytes xs)] (receiver s.state) s
  extract v t

theorem bind_eq (H : Hash) (s : Cursor) (tag : ℕ) (xs : Bytes) :
    bind H s tag xs = some (s.feed H [⟨Fin.ofNat 256 tag,xs⟩]) := by
  rfl

end Transcript

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

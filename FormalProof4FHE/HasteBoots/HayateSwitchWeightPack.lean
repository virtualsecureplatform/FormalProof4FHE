module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordBytes
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeLive
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePath
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeWeight
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedWeights

@[expose] public section
/-! The independent weight-preparation extraction has its own global numbers and pack instantiation. -/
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


abbrev Log := List Bytes
abbrev Values := List Sextic

inductive Data where
  | bytes (xs : Bytes)
  | digest (d : Digest)
  | hash (xs : Bytes)
  | elements (xs : Values)
  | element (x : Sextic)
  | limbs (xs : List Raw)
  | limb (x : Raw)
  | batches (xs : List Values) (tail : Values)
  | groups (xs : List (List Digest))
  | digests (xs : List Digest)
  | blocks (xs : List Values)
  | buffers (xs : Fin 8 → Bytes)

abbrev V := Cell Data
abbrev Mem := Locals Data Unit
abbrev Logged := Locals Data Log
abbrev Ans := Option (V × Mem)

def bytes (xs : Bytes) : V := .custom (.bytes xs)
def elems (xs : Values) : V := .custom (.elements xs)
def hash (xs : Bytes) : V := .custom (.hash xs)
def digest (d : Digest) : V := .custom (.digest d)

def width := Code.evaluate (Code.plain (X := Data) (fun _ _ => none)) Code.weightWidth 1 []

theorem width_eq : width = some (.word 256) := rfl

def globals (i : ℕ) : V :=
  match i with
  | 0 => width.getD .empty
  | 1 => .word 6
  | _ => .empty

def packCall (out : Raw → ℕ) : Calls Data Unit := fun id xs m =>
  match id,xs with
  | 38,[.custom (.limbs ys)] => some (.custom (.limbs ys),m)
  | 39,[.ptr p] =>
    match m.slots p with
    | .custom (.limbs []) => some (.absent,m)
    | .custom (.limbs (x::ys)) => some (.present (.custom (.limb x)),
        m.write p (.custom (.limbs ys)))
    | _ => none
  | 40,[.custom (.limb x)] => some (.word (out x),m)
  | 8,[.word n] => some (.custom (.bytes (littleEndian 8 n)),m)
  | 7,[.ptr p,.custom (.bytes ys)] =>
    match m.slots p with
    | .custom (.bytes buf) => some (.empty,m.write p (.custom (.bytes (buf ++ ys))))
    | _ => none
  | _,_ => none

def packVM (out : Raw → ℕ) : Machine Data Unit := ⟨globals,packCall out⟩

def packing (buf : Bytes) (xs : List Raw) : Live Data :=
  [(2,Code.borrow Code.weightPack),(5,.custom (.limbs xs)),(Code.weightPack.locals.length,.custom (.bytes buf))]

theorem pack_loop (buf : Bytes) (xs : List Raw) :
    Code.Ensures (packVM fun x => (Wire.Replay.Rust.canonical x).val) Code.weightPack 3 (6*xs.length + 2) (packing buf xs) ()
      (some (.absent,.custom (.bytes (buf ++ Serialize.bytes xs)),())) := by
  induction xs generalizing buf with
  | nil =>
    rw [show Serialize.bytes [] = [] from rfl,List.append_nil]
    intro b
    rfl
  | cons x xs ih =>
    rw [Serialize.cons,← List.append_assoc,List.length_cons,
      show 6*(xs.length+1)+2 = 6+(6*xs.length+2) by omega]
    intro b
    exact (ih (buf ++ raw (Wire.Replay.Rust.canonical x))).advance 6 ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def pack (buf : Bytes) (xs : List Raw) : Option Bytes := do
  let (_,.custom (.bytes ys),_) ← Code.mutate (packVM Words.source.value) Code.weightPack (2+(6*xs.length+2))
    [.custom (.limbs xs),Code.borrow Code.weightPack] (.custom (.bytes buf)) () | none
  pure ys

theorem pack_eq (buf : Bytes) (xs : List Raw) :
    pack buf xs = some (buf ++ Serialize.bytes xs) := by
  have run : Code.mutate (packVM fun x => (Wire.Replay.Rust.canonical x).val) Code.weightPack (2+(6*xs.length+2))
      [.custom (.limbs xs),Code.borrow Code.weightPack] (.custom (.bytes buf)) () =
      some (.absent,.custom (.bytes (buf ++ Serialize.bytes xs)),()) :=
    (pack_loop buf xs).advance 2 ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [pack,Serialize.value_eq,run]
  rfl

end Weight

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

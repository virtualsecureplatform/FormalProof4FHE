module
public import FormalProof4FHE.HasteBoots.HayateSwitchHashGroups
public import FormalProof4FHE.HasteBoots.HayateSwitchTapeFields

@[expose] public section
/-! The scalar leaf path uses the extracted limb serializer. Both
single and projected vector receivers accept the same byte appends. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw raw)
open TranscriptFrame (littleEndian)
open Wire

namespace Hashing
variable {n d width : ℕ}


abbrev Message := InputIndexedOracle.Input
abbrev Pack := Message → List Raw → Option Message

def tag := NativeTranscript.utf8 "PRS-col1"

def message (i w : ℕ) (ys : List Raw) :=
  tag ++ littleEndian 8 i ++ littleEndian 8 w ++ Serialize.bytes ys

theorem message_eq (i : ℕ) (v : Column width) :
    message i width (List.ofFn v) = leaf i (Serialize.word ∘ v) := by
  rw [message,Serialize.bytes,List.map_ofFn]
  rfl

def byte : V → Byte
  | .word n => Fin.ofNat 256 n
  | _ => 0

def edit (m : Mem) (addr : V) (f : Message → Option Message) : Answer :=
  match addr with
  | .ptr k =>
    match m.slots k with
    | .custom (.bytes buf) => (f buf).map fun u => (.empty,m.write k (.custom (.bytes u)))
    | _ => none
  | .subptr k [i] =>
    match m.slots k with
    | .custom (.messages us) => (f (us[i]?.getD [])).map fun u =>
      (.empty,m.write k (.custom (.messages (us.set i u))))
    | _ => none
  | _ => none

def leafCall (api : Backend) (pack : Pack) : Calls Data (List Message) := fun id xs m =>
  match id,xs with
  | 62,[.word _] => some (.custom (.bytes []),m)
  | 65,[x] => some (x,m)
  | 67,[.custom (.raw ys),p] => edit m p (fun u => pack u ys)
  | 89,[.word n] => some (.custom (.bytes (littleEndian 8 n)),m)
  | 180,[p,.vector n get] =>
    edit m p (fun u => some (u ++ List.ofFn fun i : Fin n => byte (get i)))
  | 180,[p,.custom (.bytes ys)] => edit m p (fun u => some (u ++ ys))
  | 270,[.custom (.raw ys)] => some (.word ys.length,m)
  | 319,[p] => edit m p (fun _ => some [])
  | _,_ => common api id xs m

def oneVM (api : Backend) (pack : Pack) : Machine Data (List Message) :=
  ⟨Code.sexticGlobal,leafCall api pack⟩

def one (api : Backend) (i : ℕ) (ys : List Raw) :=
  Code.eval (oneVM api Transcript.pack) Code.leafHash 15 [.word i,.custom (.raw ys)] []

theorem one_eq (api : Backend) (i : ℕ) (ys : List Raw) :
    let u := message i ys.length ys
    one api i ys = some (.custom (.digest (api.hash u)),[u]) := by
  unfold one
  rw [Transcript.pack_spec]
  rfl

end Hashing

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

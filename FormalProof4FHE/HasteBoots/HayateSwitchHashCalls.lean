module
public import FormalProof4FHE.HasteBoots.HayateSwitchShakeReturn
public import FormalProof4FHE.HasteBoots.HayateSwitchHashLane

@[expose] public section
/-! Hash API operations emit the messages they consume. The chunk
iterator advances only over complete batches, leaving its last partial
batch for the scalar iterator. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw raw)
open TranscriptFrame (littleEndian)
open Wire

namespace Hashing
variable {n d width : ℕ}


def update (m : Mem) (k : ℕ) (u : Input) : Answer :=
  match m.slots k with
  | .custom (.bytes buf) => (Shake.append buf u).map fun out =>
      (.empty,m.write k (.custom (.bytes out)))
  | _ => none

def extend (m : Mem) (k : ℕ) (hs : List Digest) : Answer :=
  match m.slots k with
  | .custom (.hashes ys) => some (.empty,m.write k (.custom (.hashes (ys ++ hs))))
  | _ => none

def common (api : Backend) : Calls Data (List Input) := fun id xs m =>
  match id,xs with
  | 86,[] => Shake.start.map fun b => (.custom (.bytes b),m)
  | 87,[.ptr k,.custom (.bytes u)] => update m k u
  | 90,[.ptr k] =>
    match m.slots k with
    | .custom (.bytes u) => (Shake.finish api.hash u).map fun (d,next,log) =>
        (.custom (.digest d),{m.write k (.custom (.bytes next)) with state := m.state ++ log})
    | _ => none
  | 303,[.word _] => some (.custom (.hashes []),m)
  | 322,[.custom (.messages us)] =>
    (Shake.execute (Shake.ofBackend api) us).map fun (ds,log) =>
      (.custom (.hashes ds),{m with state := m.state ++ log})
  | 323,[.ptr k,.custom (.hashes hs)] => extend m k hs
  | 334,[.ptr k,.custom (.digest r)] => extend m k [r]
  | _,_ => none

def batchNext (m : Mem) (k : ℕ) (us : List Input) : Answer :=
  if us.length < 8 then some (.absent,m)
  else some (.present (groupCell (us.take 8)),m.write k (.custom (.messages (us.drop 8))))

def parentCall (api : Backend) : Calls Data (List Input) := fun id xs m =>
  match id,xs with
  | 326,[.custom (.messages us)] => some (.word us.length,m)
  | 327,[x,.word 8] | 328,[x] | 330,[x] | 332,[x] => some (x,m)
  | 329,[.ptr k] =>
    match m.slots k with
    | .ptr p =>
      match m.slots p with
      | .custom (.messages us) => batchNext m p us
      | _ => none
    | _ => none
  | 331,[cap] => (array (cap.field 0)).map fun us => (.custom (.messages us),m)
  | 333,[.ptr k] =>
    match m.slots k with
    | .custom (.messages []) => some (.absent,m)
    | .custom (.messages (u::us)) =>
      some (.present (.custom (.bytes u)),m.write k (.custom (.messages us)))
    | _ => none
  | _,_ => common api id xs m

def parentVM (api : Backend) : Machine Data (List Input) := ⟨Code.sexticGlobal,parentCall api⟩

def hashing (hs : List Digest) (t us : List Input) : Frame :=
  ⟨10,[(2,.custom (.hashes hs)),(5,.custom (.messages us)),(9,.ptr 5)],t⟩

def scalar (hs : List Digest) (t us : List Input) : Frame :=
  ⟨19,[(2,.custom (.hashes hs)),(24,.custom (.messages us))],t⟩

abbrev Path (api : Backend) := Code.Path (parentVM api) Code.hashGroups
abbrev Total (api : Backend) := Code.Total (parentVM api) Code.hashGroups

def post (hs : List Digest) (t : List Input) (v : V) (log : List Input) : Prop :=
  v = Cell.custom (Data.hashes hs) ∧ log = t

end Hashing

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

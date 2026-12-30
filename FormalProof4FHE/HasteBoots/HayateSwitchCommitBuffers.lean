module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitLanes
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitWriter
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeCommitLeaves
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsValue
public import FormalProof4FHE.HasteBoots.HayateSwitchShakeReturn

@[expose] public section
/-! Buffers for a parallel group of eight columns. The allocator
retains no previous contents and only accepts representable byte
capacities. Updates through an enumerated element preserve every
other cell of the buffer array. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 150000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

namespace Leaf
open NativeFieldRepresentation
open WhirMultiProof (Raw raw)
open TranscriptFrame (littleEndian)

def allocate : Action
  | 504,[.vector n _] => some (.word n)
  | 157,[.word cap] => if cap < 2^63 then some (bytes []) else none
  | _,_ => none

def reserve (lanes : V) (j : ℕ) :=
  Code.evaluate (Code.plain allocate) Code.commitReserve 3
    [single lanes,single (.word j)]

theorem reserve_eq (w : ℕ) (g : Store) (j : ℕ) (hi : 24+8*w < 2^63) :
    reserve (.vector w g) j = some (bytes []) := by
  let xs := [single (.vector w g),single (.word j)]
  let m := Code.before (Code.plain allocate) Code.commitReserve 1 xs ()
  have step : Code.invoke (Code.plain allocate) Code.commitReserve 2 xs () =
      Code.resume 0 4 ((if (24+8*w%2^64)%2^64 < 2^63 then some (bytes []) else none).map (·,m)) := rfl
  rw [ite_eq_left (by omega)] at step
  unfold reserve Code.evaluate Code.eval
  rw [show 3 = 2+1 from rfl,Code.invoke_add,step]
  rfl

def bufferVM (f : V → Option V) : VM :=
  Code.plain fun id args =>
    match id,args with
    | 491,[env] => f (env.field 0)
    | _,_ => none

def create (f : V → Option V) (lanes : V) :=
  Code.evaluate (bufferVM f) Code.commitBuffers 2 [single lanes,fields []]

theorem create_eq (f : V → Option V) (w : ℕ) (g : Store) {v : V}
    (ok : f (.vector w g) = some v) :
    create f (.vector w g) = some v := by
  let vm := bufferVM f
  let xs := [single (.vector w g),fields []]
  let m := Code.before vm Code.commitBuffers 0 xs ()
  have step : Code.invoke vm Code.commitBuffers 1 xs () =
      Code.resume 0 2 ((f (.vector w g)).map (·,m)) := rfl
  rw [ok] at step
  unfold create Code.evaluate Code.eval
  rw [show 2 = 1+1 from rfl,Code.invoke_add,step]
  rfl

def buffers := create (fun v => collect 8 (reserve v))
def fresh := array 8 fun _ => bytes []

theorem buffers_eq (w : ℕ) (g : Store) (hi : 24+8*w < 2^63) :
    buffers (.vector w g) = some fresh :=
  create_eq _ w g (collect_eq fun j _ => reserve_eq w g j hi)

def put (f : Store) (j : ℕ) (xs : Bytes) : Store :=
  fun k => if k = j then bytes xs else f k

def edit (v : V) (i : ℕ) (add : Option Bytes) : Option V := do
  let .vector n f := v | none
  if i < n then
    match add with
    | none => some (.vector n (put f i []))
    | some ys => do
      let .custom (.bytes xs) := f i | none
      some (.vector n (put f i (xs ++ ys)))
  else none

theorem clear (f : Store) {i : ℕ} (hi : i < 8) :
    edit (.vector 8 f) i none = some (.vector 8 (put f i [])) := by
  simp [edit,hi]

theorem append (f : Store) {i : ℕ} (hi : i < 8) (xs ys : Bytes) :
    edit (.vector 8 (put f i xs)) i (some ys) =
      some (.vector 8 (put f i (xs ++ ys))) := by
  have same : put (put f i xs) i (xs ++ ys) = put f i (xs ++ ys) := by
    funext k
    by_cases h : k = i <;> simp [put,h]
  have eq : put f i xs i = bytes xs := ite_eq_left rfl
  rw [edit]
  simp only [hi,ite_true,eq,bytes,same]

def scalar : V → Option V
  | .word n => do
    let .word k ← Words.value (Words.word n) | none
    some (.word k)
  | _ => none

theorem scalar_eq (x : Raw) :
    scalar (Rows.word x) = some (.word (goldCanonical x)) := by
  simp only [Rows.word,scalar,Words.word_val,Words.value_eq]
  rfl

end Leaf

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

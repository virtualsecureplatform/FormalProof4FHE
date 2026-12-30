module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcArguments

@[expose] public section
/-!
# Pin the verifier entry heap to its typed calling convention
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLink

open HayateRustAccepted (Surface)
open HayateRustCalls (Value Call)
open HayateRustUllbcFrame (Image enter layout)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcPublic (Input pointer proofType deref slice)
open HayateRustUllbcPacking (Layout pack child sequence)
open HayateRustSource (sourceBody)
open HayateRustUllbcArguments (image bind actual readBack reads storage startup)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {s : Surface} {a : Call α} {x : Input}
    {fmt : Layout α} {values : List Datum} {seed : Image} {mem : Heap}
/-- Lay out the callee from its own four typed arguments. No parent
    frame is needed and the setup parameters are not passed. -/
def frame (fmt : Layout α) (s : Surface) (c : Call α) : Image :=
  let stmt := c.arg 2
  let program := match s with
    | .direct16 => Datum.data 6 none (fmt.statement stmt)
    | .batch16 | .nand17 => Datum.array (HayateRustUllbcPacking.indexed fmt.row stmt)
    | .wired17 => Datum.data 16 none
        [.vector (sequence fmt.ciphertext (stmt.get 0)),.vector (sequence fmt.gate (stmt.get 1)),
         .vector (sequence fmt.output (stmt.get 2)),.vector (sequence fmt.ciphertext (stmt.get 3))]
  image fmt.global (fmt.backing stmt) (.data 0 none (fmt.bundle (c.arg 0)))
    (.data 4 none (fmt.verifier (c.arg 1))) program
    (.data (proofType s) none (fmt.proof (c.arg 3)))

def version : Nat → Option Surface
  | 0 => some .direct16
  | 1 => some .batch16
  | 2 => some .wired17
  | 3 => some .nand17
  | _ => none

theorem tag (s : Surface) : version s.id = some s := by cases s <;> rfl
def select (fmt : Layout α) (rest : Nat → Call α → Option Image) (i : Nat) (c : Call α) :=
  match version i with
  | some s => some (frame fmt s c)
  | none => rest i c

theorem given (rest : Nat → Call α → Option Image) :
    select fmt rest s.id (child a) =
      bind fmt.global (fmt.backing (a.arg 1)) ((pack fmt a).verifierArgs s) := by
  rw [select,tag]
  cases s <;> rfl

theorem body (rest : Nat → Call α → Option Image) :
    select fmt rest s.id (child a) = some (actual (pack fmt a) s) := by
  rw [given]
  rfl

theorem untouched {i : Nat} (rest : Nat → Call α → Option Image) (later : 4 ≤ i) :
    select fmt rest i a = rest i a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le later
  rw [Nat.add_comm 4 k]
  rfl
def beginFrame (fmt : Layout α) (s : Surface) (a : Call α) :=
  layout (sourceBody s.id) (child a) (actual (pack fmt a) s)

theorem entered (rest : Nat → Call α → Option Image) :
    (select fmt rest s.id (child a)).bind (enter s.id (child a)) =
      some (beginFrame fmt s a) := by
  rw [body,Option.bind_some,startup]
  rfl

theorem read :
    readBack (beginFrame fmt s a) = some ((pack fmt a).verifierArgs s) :=
  reads startup

theorem metadata :
    (beginFrame fmt s a (.localSlot 3)).metadata = (pack fmt a).metadata s :=
  (storage startup).2.2
/-- Dispatch by the extracted method index. The four versions can
    have different encodings for data below each argument. -/
def route (formats : Surface → Layout α) (rest : Nat → Call α → Option Image)
    (i : Nat) (c : Call α) :=
  match version i with
  | some s => select (formats s) rest i c
  | none => rest i c

theorem route_at (formats : Surface → Layout α) (rest : Nat → Call α → Option Image) :
    route formats rest s.id (child a) =
      bind (formats s).global ((formats s).backing (a.arg 1))
        ((pack (formats s) a).verifierArgs s) := by
  rw [route,tag]
  exact given rest

theorem route_entry (formats : Surface → Layout α) (rest : Nat → Call α → Option Image) :
    (route formats rest s.id (child a)).bind (enter s.id (child a)) =
      some (beginFrame (formats s) s a) := by
  rw [route,tag]
  exact entered rest
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLink

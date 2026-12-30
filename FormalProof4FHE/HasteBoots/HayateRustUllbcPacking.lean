module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcEntry

@[expose] public section
/-!
# Connect the typed call and the public Rust frame layout
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPacking

open HayateRustAccepted (Surface)
open HayateRustCalls (Value Call)
open HayateRustUllbcHeap (Datum)
open HayateRustUllbcPublic (Input gateCount)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {s : Surface} {a : Call α} {v : Value α}
def sequence (f : Value α → Datum) : Value α → List Datum
  | .fields xs => xs.map f
  | .bytes bs => bs.map Datum.bits
  | _ => []

theorem length (f : Value α → Datum) (v : Value α) :
    (sequence f v).length = v.len := by
  cases v <;> simp [sequence,Value.len]

def indexed (f : Nat → Value α → List Datum) : Value α → List Datum
  | .fields xs => xs.mapIdx (fun i x => .data 6 none (f i x))
  | .bytes bs => bs.map Datum.bits
  | _ => []

theorem row_count (f : Nat → Value α → List Datum) (v : Value α) :
    (indexed f v).length = v.len := by
  cases v <;> simp [indexed,Value.len]

/-- Conversion of fields below the public calling convention. Public
    pointers, discriminants, field order and vector lengths are handled
    by the adapter. The rest of the object is passed to the child. -/
structure Layout (α : Type) where
  encode : Value α → Datum
  statement : Value α → List Datum
  global : Nat → Datum
  extra : Nat → Datum
  row : Nat → Value α → List Datum := fun _ => statement
  backing : Value α → Nat → Datum := fun _ => extra
  bundle : Value α → List Datum := sequence encode
  verifier : Value α → List Datum := sequence encode
  proof : Value α → List Datum := sequence encode
  ciphertext : Value α → Datum := encode
  gate : Value α → Datum := encode
  output : Value α → Datum := encode

variable {fmt : Layout α}

def pack (fmt : Layout α) (a : Call α) : Input :=
  let profile := (a.arg 0).get 0
  let setup := (a.arg 0).get 1
  let stmt := a.arg 1
  { bundle := fmt.bundle profile
    verifier := fmt.verifier (setup.get 0)
    parameters := fmt.encode (setup.get 1)
    direct := fmt.statement stmt
    rows := indexed fmt.row stmt
    inputs := sequence fmt.ciphertext (stmt.get 0)
    gates := sequence fmt.gate (stmt.get 1)
    outputGates := sequence fmt.output (stmt.get 2)
    outputs := sequence fmt.ciphertext (stmt.get 3)
    proof := fmt.proof (a.arg 2)
    global := fmt.global
    extra := fmt.backing stmt }
theorem count (fmt : Layout α) (s : Surface) (a : Call α) :
    (pack fmt a).size s = HayateRustPrepared.count s (a.arg 1) := by
  cases s <;> simp only [Input.size,HayateRustPrepared.count,pack,length,row_count]

theorem test (fmt : Layout α) (s : Surface) (a : Call α) :
    (pack fmt a).valid s =
      gateCount (HayateRustPrepared.count s (a.arg 1)) (decide (s = .batch16)) := by
  rw [Input.valid,count]

def child (a : Call α) : Call α :=
  { a with arg := fun
      | 0 => (a.arg 0).get 0
      | 1 => ((a.arg 0).get 1).get 0
      | 2 => a.arg 1
      | 3 => a.arg 2
      | i => a.arg i }

theorem forwarded (a : Call α) :
    (child a).arg 0 = (a.arg 0).get 0 ∧ (child a).arg 1 = ((a.arg 0).get 1).get 0 ∧
      (child a).arg 2 = a.arg 1 ∧ (child a).arg 3 = a.arg 2 :=
  ⟨rfl,rfl,rfl,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPacking

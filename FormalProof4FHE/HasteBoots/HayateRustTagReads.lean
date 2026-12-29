module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Views
public import FormalProof4FHE.HasteBoots.HayateRustSource.LiveTags

@[expose] public section
/-!
# Live tag registers at every basic block in the projected release verifier
-/
namespace FormalProof4FHE.HasteBoots.HayateRustTagReads

open HayateRustMir HayateRustRegisterView HayateRustSource
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i : Nat}
/-- Only independent registers need a raw tag. The other views
    obtain the value from an immutable data cell in the bank. -/
def observe (shape : Views) (d : Nat) (rest : List Nat) : List Nat :=
  if shape d = .separate then d :: rest else rest

def kill (d : Nat) (ds : List Nat) := ds.filter (· != d)

/-- A dead copy can read a register that no projected write has
    initialized. No guard may depend on that copy. -/
def before (shape : Views) (op : Instruction) (ds : List Nat) : List Nat :=
  match op with
  | .put d (.read src) =>
    if ds.contains d then observe shape src (kill d ds) else kill d ds
  | .put d _ | .invoke _ d .. => kill d ds
  | .visit _ => ds
  | .unwrap d => observe shape d ds

def prior (shape : Views) (ops : List Instruction) (ds : List Nat) : List Nat :=
  ops.foldr (before shape) ds

/-- Program counter zero denotes normal return, and the entry block is one. -/
def entry (i pc : Nat) : List Nat :=
  let chunk := ((liveTags i)[pc/16]?).getD []
  (chunk[pc%16]?).getD []

def successors : Terminator → List Nat
  | .abort => []
  | .ret _ => [0]
  | .jump j | .drop j | .assertOk j | .invoke _ _ j => [j+1]
  | .bool _ y n _ => [y+1,n+1]
  | .switchInt _ table other => (other+1) :: table.map (fun t => t.2+1)

def exit (i : Nat) (t : Terminator) : List Nat :=
  let ds := (successors t).flatMap (entry i)
  match t with
  | .ret _ => if (methods i).checked then observe (tags i) 0 ds else ds
  | .bool d .. | .switchInt d .. => observe (tags i) d ds
  | _ => ds

def required (i : Nat) (bb : Block) : List Nat :=
  prior (tags i) bb.instructions (exit i bb.endOp)

def valid (i : Nat) : Bool :=
  (entry i 1).isEmpty && (methods i).blocks.all fun bb =>
    (required i bb).all (entry i (bb.number+1)).contains

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem verified : (List.range 183).all valid = true := by decide +kernel

theorem checked (bound : i < 183) : valid i = true :=
  List.all_eq_true.mp verified i (List.mem_range.mpr bound)
end
end FormalProof4FHE.HasteBoots.HayateRustTagReads

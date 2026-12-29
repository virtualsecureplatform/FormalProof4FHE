module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Blocks
public import FormalProof4FHE.HasteBoots.HayateRustSource.Capacities

@[expose] public section
/-!
# A bound on nested child transcript construction from the extracted control flow
-/
namespace FormalProof4FHE.HasteBoots.HayateRustForks

open HayateRustMir HayateRustCalls HayateRustSource
open HayateRustFlow (Event)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {D : Type} {i j k pc : Nat} {m : Method} {r s : Register}
    {bb : Block} {xs ys : List (Tick D)} {ops : List Instruction} {op : Instruction}
    {ref : SiteRef} {arm : Arm} {exit : Destinations}
/-- Each block stores an upper bound on how many children may
still be opened in the current activation, including all nested calls. -/
def credit (i pc : Nat) := (capacities i >>> (3 * pc)) % 8

def cost : Target → Nat
  | .body j => credit j 1
  | .foreign name =>
    if name = "helper::transcript::impl::fork_classical_extension" then 1 else 0

def visit (m : Method) (r : SiteRef) := cost (m.sites r.letter).target

def price (m : Method) : Instruction → Nat
  | .visit ref | .invoke ref _ _ _ => visit m ref
  | _ => 0

def flat (m : Method) : Instruction → Bool
  | .invoke _ _ _ (some r) => visit m r == 0
  | _ => true

def charge (m : Method) (ops : List Instruction) := (ops.map (price m)).sum

def hook (m : Method) : Option SiteRef → Nat
  | some ref => visit m ref
  | none => 0

def fits (m : Method) (i n limit : Nat) : Destinations → Bool
  | .stop => true
  | .goto dst => n + credit i dst ≤ limit
  | .choose arms =>
    arms.all fun a => n + hook m a.marker + credit i a.dst ≤ limit

def check (m : Method) (i : Nat) (bb : Block) :=
  bb.instructions.all (flat m) &&
    fits m i (charge m bb.instructions) (credit i (bb.number + 1)) (bb.endOp.exits m.checked)

def verified (i : Nat) :=
  credit i 1 ≤ 4 && (methods i).blocks.all (check (methods i) i)

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 80000 in
private theorem finite : (List.range 183).all verified = true := by decide +kernel

theorem all (i : Nat) : verified i = true := by
  by_cases h : i < 183
  · exact List.all_eq_true.mp finite _ (List.mem_range.mpr h)
  obtain ⟨n,rfl⟩ : ∃ n, i = n + 183 := ⟨i - 183,by omega⟩
  exact List.all_eq_true.mp finite 0 (by simp)

theorem bound (i : Nat) : credit i 1 ≤ 4 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (all i)).1

theorem checked (h : bb ∈ (methods i).blocks) :
    bb.instructions.all (flat (methods i)) = true ∧
    fits (methods i) i (charge (methods i) bb.instructions)
      (credit i (bb.number + 1)) (bb.endOp.exits (methods i).checked) = true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (all i)).2 bb h)
end
end FormalProof4FHE.HasteBoots.HayateRustForks

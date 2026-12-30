module
public import FormalProof4FHE.HasteBoots.HayateRustWordOrigins
public import FormalProof4FHE.HasteBoots.HayateRustSource.Indexing

@[expose] public section
/-!
# Incoming guards for index projections, division and remainder
-/
namespace FormalProof4FHE.HasteBoots.HayateRustGuardedSites

open HayateRustMir HayateRustSource HayateRustSource.Assertions
open HayateRustSource.Words (Op Expr Write writes)
open HayateRustSource.Indexing (Access accesses)
open HayateRustWordEval (Lane safe)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d n pc : Nat} {bb : Block} {t : Test} {r : Register} {a : Access}
    {expr : Expr} {x y : Operand}
inductive Guard
  | bound (index size : Operand)
  | division (divisor : Operand)
  | remainder (divisor : Operand)
  deriving DecidableEq

def condition (t : Test) :=
  match t.kind with
  | .bound => Guard.bound t.left t.right
  | .division => .division t.left
  | .remainder => .remainder t.left

def operation : Expr → Option Guard
  | .binary .div _ y => some (.division y)
  | .binary .rem _ y => some (.remainder y)
  | _ => none

def access (a : Access) := Guard.bound a.index a.length

def guards (i j : Nat) : List Guard :=
  (accesses i j).map access ++ (writes i j).filterMap (fun w => operation w.value)

def trigger (i : Nat) (bb : Block) :=
  match bb.endOp with
  | .assertOk _ => HayateRustAssertSites.lookup i bb.number
  | _ => none

def constant : Guard → Bool
  | .bound (.literal x) (.literal y) => decide (x < y ∧ y < 2^64)
  | _ => false

def covers (t : Option Test) (g : Guard) :=
  constant g || decide (t.map condition = some g)

def edge (i : Nat) (bb : Block) : Nat → Bool
  | 0 => true
  | j+1 => (guards i j).all (covers (trigger i bb))

def different (d : Nat) : Operand → Bool
  | .reg x => d != x
  | .literal _ => true

def preserves (a : Access) : Statement → Bool
  | .other d | .use d _ | .live d => different d a.index && different d a.length
  | _ => false

def prefixOK (bb : Block) (a : Access) :=
  decide (a.ordinal < bb.statements.length) &&
    (bb.statements.take a.ordinal).all (preserves a)

def valid (i : Nat) (bb : Block) :=
  (HayateRustTagReads.successors bb.endOp).all (edge i bb) &&
  (accesses i bb.number).all (prefixOK bb) &&
  (writes i bb.number).all (fun w => (operation w.value).isNone || w.ordinal == 0) &&
  match trigger i bb with
  | none => true
  | some t => (guards i t.target).contains (condition t)

set_option maxRecDepth 72000 in
set_option maxHeartbeats 210000000 in
theorem verified : (List.range count).all (fun i =>
    (guards i 0).isEmpty && (methods i).blocks.all (valid i)) = true := by
  decide +kernel

theorem checked (top : i < count) (mem : bb ∈ (methods i).blocks) : valid i bb = true := by
  have h := List.all_eq_true.mp verified i (List.mem_range.mpr top)
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 bb mem

theorem entry (top : i < count) : guards i 0 = [] := by
  have h := List.all_eq_true.mp verified i (List.mem_range.mpr top)
  exact List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp h).1

theorem before (top : i < count) (mem : bb ∈ (methods i).blocks)
    (pos : a ∈ accesses i bb.number) :
    a.ordinal < bb.statements.length ∧
    (bb.statements.take a.ordinal).all (preserves a) = true := by
  have h := checked top mem
  simp only [valid,Bool.and_eq_true] at h
  simpa only [prefixOK,Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.1.1.2 a pos

theorem actual (top : i < count) (mem : bb ∈ (methods i).blocks)
    (test : trigger i bb = some t) : condition t ∈ guards i t.target := by
  have h := (Bool.and_eq_true_iff.mp (checked top mem)).2
  rw [test] at h
  exact List.contains_iff_mem.mp h
end
end FormalProof4FHE.HasteBoots.HayateRustGuardedSites

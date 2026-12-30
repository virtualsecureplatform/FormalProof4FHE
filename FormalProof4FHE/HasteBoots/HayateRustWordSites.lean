module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Words
public import FormalProof4FHE.HasteBoots.HayateRustAssertSites

@[expose] public section
/-!
# Exact statement positions for local scalar operations and compiler checks
-/
namespace FormalProof4FHE.HasteBoots.HayateRustWordSites

open HayateRustMir HayateRustSource HayateRustSource.Assertions
open HayateRustSource.Words (Op Expr Write writes)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d : Nat} {bb : Block} {t : Test} {w : Write} {e : Expr}
def expression (i j k : Nat) : Option Expr :=
  ((writes i j).find? (fun w => w.ordinal == k)).map Write.value

def comparison (t : Test) : Expr :=
  .binary (match t.kind with | .bound => .lt | _ => .eq) t.left t.right

def locals : Operand → List Nat
  | .reg d => [d]
  | .literal _ => []

def reads : Expr → List Nat
  | .constant _ => []
  | .binary _ x y => locals x ++ locals y

def validArg (i : Nat) : Operand → Bool
  | .reg d => decide (tags i d = .separate)
  | .literal n => decide (n < 2^64)

def validExpr (i : Nat) : Expr → Bool
  | .constant n => decide (n < 2^64)
  | .binary _ x y => validArg i x && validArg i y

def destination (bb : Block) (k : Nat) :=
  match bb.statements[k]? with
  | some (.other d) => some d
  | _ => none

def valid (i : Nat) (bb : Block) (w : Write) :=
  decide (destination bb w.ordinal = some w.slot ∧ tags i w.slot = .separate ∧
    expression i bb.number w.ordinal = some w.value) &&
  ((producers i).write bb.number w.ordinal).isNone && validExpr i w.value

def check (i : Nat) (bb : Block) :=
  (writes i bb.number).all (valid i bb) &&
  match HayateRustAssertSites.lookup i bb.number with
  | none => true
  | some t => decide (expression i bb.number t.ordinal = some (comparison t))

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 65000 in
theorem verified : (List.range count).all (fun i => (methods i).blocks.all (check i)) = true := by
  decide +kernel

theorem checked (top : i < count) (hit : bb ∈ (methods i).blocks) : check i bb = true :=
  List.all_eq_true.mp (List.all_eq_true.mp verified i (List.mem_range.mpr top)) bb hit

theorem computed (top : i < count) (hit : bb ∈ (methods i).blocks)
    (present : HayateRustAssertSites.lookup i bb.number = some t) :
    expression i bb.number t.ordinal = some (comparison t) := by
  have h := (Bool.and_eq_true_iff.mp (checked top hit)).2
  rw [present] at h
  exact of_decide_eq_true h

theorem definition_at (h : destination bb k = some d) :
    bb.statements[k]? = some (.other d) := by
  unfold destination at h
  split at h
  · rename_i v eq
    rw [eq,Option.some.inj h]
  · contradiction

theorem row (top : i < count) (hit : bb ∈ (methods i).blocks) (mem : w ∈ writes i bb.number) :
    bb.statements[w.ordinal]? = some (.other w.slot) ∧ tags i w.slot = .separate ∧
    expression i bb.number w.ordinal = some w.value ∧
    (producers i).write bb.number w.ordinal = none ∧ validExpr i w.value = true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked top hit)).1 w mem
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at h
  exact ⟨definition_at h.1.1.1,h.1.1.2.1,h.1.1.2.2,h.1.2,h.2⟩

theorem located (top : i < count) (hit : bb ∈ (methods i).blocks)
    (found : expression i bb.number k = some e) :
    (∃ d, bb.statements[k]? = some (.other d) ∧ tags i d = .separate) ∧
    (producers i).write bb.number k = none ∧ validExpr i e = true := by
  obtain ⟨w,h,rfl⟩ := Option.map_eq_some_iff.mp found
  have eq := List.find?_some h
  have same : w.ordinal = k := beq_iff_eq.mp eq
  subst k
  obtain ⟨slot,view,_,producer,args⟩ := row top hit (List.mem_of_find?_eq_some h)
  exact ⟨⟨w.slot,slot,view⟩,producer,args⟩
end
end FormalProof4FHE.HasteBoots.HayateRustWordSites

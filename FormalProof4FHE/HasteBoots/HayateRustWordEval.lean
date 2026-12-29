module
public import FormalProof4FHE.HasteBoots.HayateRustWordSites
public import FormalProof4FHE.HasteBoots.HayateRustTagOrigins

@[expose] public section
/-!
# Word operations on a 64-bit target and the normal outcome of each assertion
-/
namespace FormalProof4FHE.HasteBoots.HayateRustWordEval

open HayateRustMir HayateRustSource HayateRustSource.Assertions
open HayateRustSource.Words (Op Expr Write writes)
open HayateRustCalls (Call)
open HayateRustTagOrigins (Origin replace)
open HayateRustWordSites (comparison)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {i j k d : Nat} {bb : Block} {t : Test} {e : Expr}
    {o : Origin} {r r' : Register} {x : Operand}
abbrev Lane := BitVec 64

/-- Register zero is the return place. Rust arguments start at one. -/
def initial (a : Call α) : Register
  | 0 => 0
  | d+1 => (a.arg d).num

def raw (a : Call α) (o : Origin) (r : Register) : Register :=
  replace (initial a) o r

theorem restored (a : Call α) (init : Register) :
    raw a o (replace init o r) = raw a o r :=
  HayateRustTagOrigins.twice _ _

def read (r : Register) : Operand → Lane
  | .reg d => BitVec.ofNat 64 (r d)
  | .literal n => BitVec.ofNat 64 n

def flag (b : Bool) : Lane := BitVec.ofNat 64 b.toNat

def apply (x y : Lane) : Op → Lane
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .shl => x <<< (y.toNat % 64)
  | .band => x &&& y
  | .bor => x ||| y
  | .div => x / y
  | .rem => x % y
  | .lt => flag (decide (x.toNat < y.toNat))
  | .le => flag (decide (x.toNat ≤ y.toNat))
  | .gt => flag (decide (x.toNat > y.toNat))
  | .ge => flag (decide (x.toNat ≥ y.toNat))
  | .eq => flag (x == y)
  | .ne => flag (x != y)

def eval (r : Register) : Expr → Nat
  | .constant n => n % 2^64
  | .binary op x y => (apply (read r x) (read r y) op).toNat

/-- Division and remainder only have a normal result for a nonzero divisor. -/
def defined (r : Register) : Expr → Prop
  | .binary .div _ y | .binary .rem _ y => (read r y).toNat ≠ 0
  | _ => True

theorem size (r : Register) (e : Expr) : eval r e < 2^64 := by
  cases e with
  | constant n => exact Nat.mod_lt _ (by decide)
  | binary op x y => exact BitVec.isLt _

def expected (t : Test) : Nat :=
  match t.kind with
  | .bound => 1
  | .division | .remainder => 0

def safe (r : Register) (t : Test) : Prop :=
  match t.kind with
  | .bound => (read r t.left).toNat < (read r t.right).toNat
  | .division | .remainder => (read r t.left).toNat ≠ 0

theorem comparison_defined (r : Register) (t : Test) : defined r (comparison t) := by
  cases t with | mk _ _ _ _ kind _ _ => cases kind <;> trivial

theorem flag_eq (b : Bool) : (flag b).toNat = b.toNat := by cases b <;> rfl

theorem less (x y : Lane) :
    (apply x y .lt).toNat = 1 ↔ x.toNat < y.toNat := by
  by_cases h : x.toNat < y.toNat <;> simp [apply,flag_eq,h]

theorem nonzero (x : Lane) :
    (apply x (read r (.literal 0)) .eq).toNat = 0 ↔ x.toNat ≠ 0 := by
  change (flag (x == (0 : BitVec 64))).toNat = 0 ↔ _
  by_cases h : x = 0
  · simp [flag_eq,h]
  · have ne : x.toNat ≠ 0 := fun eq => h (BitVec.eq_of_toNat_eq eq)
    rw [beq_eq_false_iff_ne.mpr h]
    exact iff_of_true rfl ne

theorem normally (pos : HayateRustAssertSites.Position i bb t) :
    eval r (comparison t) = expected t ↔ safe r t := by
  have valid := pos.test
  unfold comparison expected safe
  cases h : t.kind with
  | bound => exact less _ _
  | division | remainder =>
    rw [h] at valid
    have zero : t.right = .literal 0 := by
      unfold HayateRustAssertSites.divisor at valid
      split at valid <;> first | assumption | contradiction
    rw [zero]
    exact nonzero _

theorem independent (allow : HayateRustAssertSites.allowed i d x = true)
    (agree : ∀ y, y ≠ d → r y = r' y) : read r x = read r' x := by
  cases x with
  | literal => rfl
  | reg q =>
    simp only [HayateRustAssertSites.allowed,decide_eq_true_eq] at allow
    rw [read,read,agree q allow.1]

theorem same_comparison (pos : HayateRustAssertSites.Position i bb t)
    (agree : ∀ y, y ≠ t.slot → r y = r' y) :
    eval r (comparison t) = eval r' (comparison t) := by
  simp only [comparison,eval,independent pos.left agree,independent pos.right agree]

theorem read_eq (agree : ∀ d ∈ HayateRustWordSites.locals x, r d = r' d) :
    read r x = read r' x := by
  cases x with
  | literal => rfl
  | reg d => rw [read,read,agree d List.mem_cons_self]

theorem depends (agree : ∀ d ∈ HayateRustWordSites.reads e, r d = r' d) :
    eval r e = eval r' e ∧ (defined r e ↔ defined r' e) := by
  cases e with
  | constant => exact ⟨rfl,Iff.rfl⟩
  | binary op x y =>
    have left : read r x = read r' x :=
      read_eq fun d mem => agree d (List.mem_append_left _ mem)
    have right : read r y = read r' y :=
      read_eq fun d mem => agree d (List.mem_append_right _ mem)
    exact ⟨by rw [eval,eval,left,right],by cases op <;> simp only [defined,right]⟩
end
end FormalProof4FHE.HasteBoots.HayateRustWordEval

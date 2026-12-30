module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcAlignment
public import FormalProof4FHE.HasteBoots.HayateRustWordEval

@[expose] public section
/-!
# Recover scalar expressions and assertion tests from the typed statements
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcWords

open HayateRustUllbc HayateRustSource
open HayateRustSource.Words (Expr Op Write writes)
open HayateRustSource.Assertions (Test)
open HayateRustWordSites (expression)
open HayateRustWordEval (expected)
open HayateRustAssertSites (lookup)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d : Nat} {bb : BasicBlock} {w : Write} {e : Expr} {t : Test}
/-- Storage death and place mentions keep their position in the
    source. They do not occupy a verifier instruction. -/
def kept : Step → Bool
  | .assign .. | .live _ => true
  | .dead _ | .mention _ => false

def steps (bb : BasicBlock) := bb.body.filter kept

def arg : Operand → Option Assertions.Operand
  | .lit (.uint .usize n) t => if t = releaseLayout.unsigned .usize then some (.literal n) else none
  | .copy (.slot s t) | .move (.slot s t) =>
    if t = releaseLayout.unsigned .usize then some (.reg s) else none
  | _ => none

def op : BinOp → Option Op
  | .wrapAdd => some .add
  | .wrapSub => some .sub
  | .wrapMul => some .mul
  | .wrapShl => some .shl
  | .div => some .div
  | .rem => some .rem
  | .bitAnd => some .band
  | .bitOr => some .bor
  | .eq => some .eq
  | .ne => some .ne
  | .lt => some .lt
  | .le => some .le
  | .gt => some .gt
  | .ge => some .ge
  | .wrapShr | .offset | .bitXor => none

def result : BinOp → Nat
  | .eq | .ne | .lt | .le | .gt | .ge => releaseLayout.boolean
  | _ => releaseLayout.unsigned .usize

def scalar (ty : Nat) : Value → Option Expr
  | .use (.lit (.bool b) t) _ =>
    if ty = releaseLayout.boolean ∧ t = ty then some (.constant b.toNat) else none
  | .use (.lit (.uint .usize n) t) _ =>
    if ty = releaseLayout.unsigned .usize ∧ t = ty then some (.constant n) else none
  | .binary f x y =>
    if ty = result f then do
      let a ← arg x
      let b ← arg y
      return .binary (← op f) a b
    else none
  | _ => none

def write : Step → Option (Nat × Expr)
  | .assign (.slot s ty) v => (scalar ty v).map (fun value => (s,value))
  | _ => none

def formula (bb : BasicBlock) (k : Nat) := (steps bb)[k]?.bind write

def matchesWrite (bb : BasicBlock) (w : Write) :=
  decide (formula bb w.ordinal = some (w.slot,w.value))
def samePanic : Panic → Assertions.Kind → Bool
  | .bounds .., .bound | .division _, .division | .remainder _, .remainder => true
  | _, _ => false

def guardSite (i : Nat) (bb : BasicBlock) :=
  match bb.exit, lookup i bb.number with
  | .check (.move (.slot d ty)) expect why dest _, some t =>
    decide (t.slot = d ∧ ty = releaseLayout.boolean ∧ expected t = expect.toNat ∧
      t.target = dest) && samePanic why t.kind
  | .check .., _ | _, some _ => false
  | _, none => true

def check (i : Nat) (bb : BasicBlock) :=
  (writes i bb.number).all (matchesWrite bb) && guardSite i bb

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 65000 in
theorem verified : (List.range count).all (fun i => (sourceBody i).blocks.all (check i)) = true := by
  decide +kernel

theorem checked (top : i < count) (hit : bb ∈ (sourceBody i).blocks) : check i bb = true :=
  List.all_eq_true.mp (List.all_eq_true.mp verified i (List.mem_range.mpr top)) bb hit

theorem row (top : i < count) (hit : bb ∈ (sourceBody i).blocks) (mem : w ∈ writes i bb.number) :
    formula bb w.ordinal = some (w.slot,w.value) :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked top hit)).1 w mem)

theorem expression_at (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (found : expression i bb.number k = some e) :
    ∃ d, formula bb k = some (d,e) := by
  obtain ⟨w,h,rfl⟩ := Option.map_eq_some_iff.mp found
  have eq := List.find?_some h
  have same : w.ordinal = k := beq_iff_eq.mp eq
  subst k
  exact ⟨w.slot,row top hit (List.mem_of_find?_eq_some h)⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcWords

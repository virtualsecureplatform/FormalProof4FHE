module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathBits

@[expose] public section
/-!
# Compare the extracted usize and Boolean assignments to the projected expressions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathScalar

open HayateRustSource (sourceBody count siteHooks releaseLayout)
open HayateRustUllbc (BasicBlock End Invocation Step Place Operand Value BinOp)
open HayateRustUllbcHeap (Heap Datum Root Address operand)
open HayateRustUllbcMerkleEntry (method raw top)
open HayateRustUllbcStore (replace write store)
open HayateRustUllbcDriver (Handler Next Receipt block)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcCall (Request Reply Service prepare invoke)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcRvalue (step assign evaluate ascribe binary borrow calculate)
open HayateRustUllbcPhases (phases instructions Phase Action)
open HayateRustUllbcBlock (tick act beforeExit)
open HayateRustUllbcSchedule (clear schedule)
open HayateRustUllbcMove (take takeAll original)
open HayateRustUllbcPathWalk (Facts Copied Walk Recorded)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {mem after post out cur : Heap} {bb : BasicBlock} {term : End}
    {x y : Operand} {v w : Datum} {src : Place} {rhs : Value} {st : Step}
    {svc : Service} {ph : Phase} {i j k d t n : Nat} {xs : List Operand}
    {vs : List Datum} {inv : Invocation} {r : Next S} {pc : Option Nat}
    {cleanup : Dispose} {s : S} {h : Handler S}

open HayateRustUllbcPathBits (Earlier taken assigned)
open HayateRustMir (Register)
open HayateRustSource
open HayateRustSource.Words (Expr Op)
open HayateRustUllbcWords (arg op scalar)
open HayateRustWordEval (read eval)

variable {reg : Register} {a b : Assertions.Operand} {f : BinOp}
    {e : Expr} {g : Op} {ds : List Nat}

def Matches (ds : List Nat) (mem : Heap) (reg : Register) :=
  ∀ d ∈ ds, ∀ n, mem (.localSlot d) = .bits n → reg d = n

theorem Matches.earlier (match₀ : Matches ds mem reg) (before : Earlier mem after) :
    Matches ds after reg := fun d hd n eq => match₀ d hd n (before d n eq)

def needs (ds : List Nat) : Assertions.Operand → Bool
  | .reg d => ds.contains d
  | .literal _ => true

def ready (ds : List Nat) : Expr → Bool
  | .constant _ => true
  | .binary _ x y => needs ds x && needs ds y

theorem direct (slot : x.direct = some d) (ok : take mem x = some (v,after)) :
    mem (.localSlot d) = v := by
  have seen := original ok
  apply HayateRustUllbcBranchReads.present
  cases x with
  | lit => contradiction
  | copy p | move p =>
    cases p <;> try contradiction
    cases slot
    exact seen

theorem bit (eq : v.bits? = some n) : v = .bits n := by
  cases v <;> cases eq
  rfl

theorem operand_eq (match₀ : Matches ds mem reg) (use : needs ds a = true)
    (input : arg x = some a) (ok : take mem x = some (v,after)) (bits : v.bits? = some n) :
    x.ty = releaseLayout.unsigned .usize ∧
      read reg a = BitVec.ofNat 64 n ∧ Earlier mem after := by
  have seen := original ok
  unfold arg at input
  split at input
  · split at input
    · rename_i ty
      cases input
      cases seen
      cases bits
      exact ⟨ty,rfl,taken rfl ok⟩
    contradiction
  · split at input
    · rename_i ty
      cases input
      rw [needs,List.contains_iff_mem] at use
      have read₀ := (HayateRustUllbcBranchReads.present seen).trans (bit bits)
      exact ⟨ty,by rw [HayateRustWordEval.read,match₀ _ use n read₀],taken rfl ok⟩
    contradiction
  · split at input
    · rename_i ty
      cases input
      rw [needs,List.contains_iff_mem] at use
      have read₀ := (HayateRustUllbcBranchReads.present seen).trans (bit bits)
      exact ⟨ty,by rw [HayateRustWordEval.read,match₀ _ use n read₀],taken rfl ok⟩
    contradiction
  contradiction

theorem calculated (kind : op f = some g)
    (ok : calculate (releaseLayout.unsigned .usize) f i j = some n) :
    n = (HayateRustWordEval.apply (BitVec.ofNat 64 i) (BitVec.ofNat 64 j) g).toNat := by
  unfold calculate at ok
  rw [ite_eq_left (Or.inl rfl)] at ok
  unfold HayateRustUllbcRvalue.word at ok
  dsimp only at ok
  split at ok
  · contradiction
  cases f <;> first | contradiction | (rw [kind] at ok; cases ok; rfl)

theorem binary_eq (match₀ : Matches ds mem reg) (rx : needs ds a = true) (ry : needs ds b = true)
    (left : arg x = some a) (right : arg y = some b) (kind : op f = some g)
    (ok : binary mem f x y = some (v,after)) :
    v = .bits (eval reg (.binary g a b)) := by
  rw [binary] at ok
  obtain ⟨⟨l,next⟩,took,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨r,last⟩,took',rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,li,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨j,rj,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨n,work,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨ty,lhs,prior⟩ := operand_eq match₀ rx left took li
  have rhs₀ := (operand_eq (match₀.earlier prior) ry right took' rj).2.1
  rw [ty] at work
  rw [eval,lhs,rhs₀,calculated kind work]

def regular (t : Nat) : Value → Bool
  | .use x@(.lit (.uint _ n) _) _ =>
    (HayateRustSource.equivalentDecls x.ty t).isNone && decide (n < 2^64)
  | .use x _ => (HayateRustSource.equivalentDecls x.ty t).isNone
  | _ => true

theorem value_eq (match₀ : Matches ds mem reg) (use : ready ds e = true)
    (shape : scalar t rhs = some e) (normal : regular t rhs = true)
    (ok : evaluate mem rhs = some (v,after)) (next : ascribe t rhs v = some w) :
    w = .bits (eval reg e) := by
  unfold scalar at shape
  split at shape
  · split at shape <;> try contradiction
    cases shape
    unfold regular at normal
    rw [Option.isNone_iff_eq_none] at normal
    rw [ascribe,normal] at next
    cases next
    have val := original ok
    cases val
    have small (b : Bool) : b.toNat < 2^64 := by cases b <;> decide
    rw [eval,Nat.mod_eq_of_lt (small _)]
    rfl
  · split at shape <;> try contradiction
    cases shape
    rw [regular,Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at normal
    rw [ascribe,normal.1] at next
    cases next
    have val := original ok
    cases val
    rw [eval,Nat.mod_eq_of_lt normal.2]
    rfl
  · split at shape <;> try contradiction
    obtain ⟨a,left,rest⟩ := Option.bind_eq_some_iff.mp shape
    obtain ⟨b,right,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨g,kind,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    cases next
    rw [ready,Bool.and_eq_true] at use
    exact binary_eq match₀ use.1 use.2 left right kind ok
  contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathScalar

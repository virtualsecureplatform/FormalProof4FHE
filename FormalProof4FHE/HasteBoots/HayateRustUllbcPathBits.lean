module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathWalk

@[expose] public section
/-!
# Recover scalar inputs through moves and storage lifetimes
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathBits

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

/-- A move can clear an earlier scalar but cannot create a new one. -/
def Earlier (mem after : Heap) :=
  ∀ d n, after (.localSlot d) = .bits n → mem (.localSlot d) = .bits n

theorem unchanged : Earlier mem mem := fun _ _ h => h

theorem Earlier.trans (first : Earlier mem cur) (next : Earlier cur after) :
    Earlier mem after := fun _ _ h => first _ _ (next _ _ h)

theorem erased : Earlier mem (replace mem (.localSlot d) .vacant) := by
  intro e n got
  unfold replace at got
  split at got
  · contradiction
  exact got

theorem cleared (dead : List Nat) : Earlier mem (clear mem dead) := by
  induction dead generalizing mem with
  | nil => exact unchanged
  | cons d ds ih => exact erased.trans (ih (mem := replace mem (.localSlot d) .vacant))

theorem flushed (i : Nat) (bb : BasicBlock) : Earlier mem (beforeExit i bb mem) := by
  dsimp only [beforeExit]
  cases HayateRustUllbcPhases.ending i bb (schedule bb.body).finalDead
  · exact cleared _
  exact unchanged

def plain : Operand → Bool
  | .move (.slot ..) => true
  | .move _ => false
  | _ => true

theorem taken (allowed : plain x = true) (ok : take mem x = some (v,after)) :
    Earlier mem after := by
  have eq := original ok
  simp only [take,eq,Option.bind_eq_bind,Option.bind_some] at ok
  cases x with
  | move p =>
    cases p <;> try contradiction
    cases ok
    exact erased
  | _ => cases ok; exact unchanged

theorem many (allowed : xs.all plain = true) (ok : takeAll mem xs = some (vs,after)) :
    Earlier mem after := by
  induction xs generalizing mem vs with
  | nil => cases ok; exact unchanged
  | cons x xs ih =>
    obtain ⟨v,next,tail,a,b,_⟩ := HayateRustUllbcMove.cons ok
    obtain ⟨front,rest⟩ := Bool.and_eq_true_iff.mp allowed
    exact (taken front a).trans (ih rest b)

def simple : Value → Bool
  | .use x _ | .ref _ _ x | .rawShared _ x | .cast _ x | .repeatValue x .. => plain x
  | .discriminant _ => true
  | .binary _ x y => plain x && plain y
  | .aggregate _ xs => xs.all plain

theorem borrowed (allowed : plain x = true) (ok : borrow mem src x = some (v,after)) :
    Earlier mem after := by
  rw [borrow] at ok
  obtain ⟨a,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨md,next⟩,read,res⟩ := Option.bind_eq_some_iff.mp rest
  have prior := taken allowed read
  simp only at res
  split at res
  · cases res; exact prior
  · split at res
    · split at res
      · cases res; exact prior
      contradiction
    cases res; exact prior
  contradiction

theorem evaluated (allowed : simple rhs = true) (ok : evaluate mem rhs = some (v,after)) :
    Earlier mem after := by
  cases rhs <;> rw [evaluate] at ok
  case use => exact taken allowed ok
  case ref => exact borrowed allowed ok
  case rawShared => exact borrowed allowed ok
  case cast =>
    obtain ⟨⟨_,next⟩,read,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact taken allowed read
  case binary =>
    rw [simple,Bool.and_eq_true] at allowed
    rw [binary] at ok
    obtain ⟨⟨_,next⟩,l,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,last⟩,r,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact (taken allowed.1 l).trans (taken allowed.2 r)
  case aggregate =>
    obtain ⟨⟨_,next⟩,read,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact many allowed read
  case repeatValue =>
    obtain ⟨⟨_,next⟩,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact taken allowed read
  case discriminant =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact unchanged

theorem assigned (ok : assign mem (.slot d t) rhs = some after) :
    ∃ v cur w, evaluate mem rhs = some (v,cur) ∧ ascribe t rhs v = some w ∧
      after = replace cur (.localSlot d) w := by
  rw [assign] at ok
  obtain ⟨⟨v,next⟩,read,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨w,cast,eq⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨v,next,w,read,cast,(Option.some.inj eq).symm⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathBits

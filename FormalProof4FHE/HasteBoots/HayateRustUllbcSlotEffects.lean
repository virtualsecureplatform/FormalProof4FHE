module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcDigestReturns

@[expose] public section
/-!
# Track untouched frame slots across argument moves and expression evaluation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSlotEffects

open HayateRustUllbc (Step Place Value Operand Invocation Target End BasicBlock)
open HayateRustUllbcHeap (Datum Address Root Heap)
open HayateRustUllbcGuards (separate avoids nonmoving)
open HayateRustUllbcSeparate (writing taking borrowed untouched kept)
open HayateRustUllbcRvalue (step assign evaluate binary)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcCall (prepare Request Function resolve)
open HayateRustUllbcExit (Dispose leave asserted branch switch)
open HayateRustUllbcGuardTail (SafeDrop dropped reading)
open HayateRustUllbcDriver (Handler call Receipt block Next)
open HayateRustUllbcReplay (completed)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d : Nat} {bb : BasicBlock} {e : End}
    {p : Place} {test : Operand} {val : Value} {inv : Invocation} {st : Step}
    {args : List Operand} {steps : List Step} {v : Datum} {xs : List Datum}
    {mem after post out : Heap} {s t : S} {h : Handler S} {r : Next S}
    {req : Request} {ev : Option Receipt} {pc : Option Nat} {cleanup : Dispose}
/-- Moving a different field is safe here only if its base slot is
    different. A dereference is never considered disjoint by this test. -/
def protects (d : Nat) : Value → Bool
  | .use x _ | .cast _ x | .repeatValue x .. => avoids d x
  | .ref _ _ x | .rawShared _ x => nonmoving x
  | .discriminant _ => true
  | .binary _ x y => avoids d x && avoids d y
  | .aggregate _ args => args.all (avoids d)

def check (d : Nat) : Step → Bool
  | .assign dst rhs => separate d dst && protects d rhs
  | other => HayateRustUllbcGuards.keeps d other

def arguments (d : Nat) (inv : Invocation) : Bool :=
  inv.args.all (avoids d) &&
    match inv.func with
    | .indirect x => avoids d x
    | _ => true

def exits (d : Nat) : End → Bool
  | .bool x .. | .switchInt x .. | .check x .. => avoids d x
  | .drop p .. => d == 0 && separate d p
  | _ => true

theorem moves (sep : args.all (avoids d) = true) (ok : takeAll mem args = some (xs,out)) :
    out (.localSlot d) = mem (.localSlot d) := by
  induction args generalizing mem xs with
  | nil => cases ok; rfl
  | cons x rest ih =>
    obtain ⟨_,next,_,one,tail,_⟩ := HayateRustUllbcMove.cons ok
    obtain ⟨here,later⟩ := Bool.and_eq_true_iff.mp sep
    exact (ih later tail).trans (taking here one)

theorem moved (sep : arguments d inv = true) (ok : prepare mem inv = some (req,after)) :
    after (.localSlot d) = mem (.localSlot d) := by
  obtain ⟨_,_,current,fn,read⟩ := HayateRustUllbcCall.prepared ok
  obtain ⟨args,sel⟩ := Bool.and_eq_true_iff.mp sep
  rw [moves args read]
  cases ft : inv.func <;> rw [ft] at fn sel
  case indirect =>
    rw [resolve] at fn
    obtain ⟨⟨v,_⟩,take₀,eq⟩ := Option.bind_eq_some_iff.mp fn
    cases v <;> try contradiction
    rw [← (Prod.mk.inj (Option.some.inj eq)).2]
    exact taking sel take₀
  all_goals rw [← (Prod.mk.inj (Option.some.inj fn)).2]
theorem evaluated (sep : protects d val = true) (ok : evaluate mem val = some (v,out)) :
    out (.localSlot d) = mem (.localSlot d) := by
  cases val with
  | «use» => exact taking sep ok
  | discriminant =>
    rw [untouched (by rfl) ok]
  | ref | rawShared =>
    all_goals
      rw [evaluate] at ok
      rw [borrowed sep ok]
  | binary =>
    rw [evaluate,binary] at ok
    obtain ⟨⟨a,next⟩,fst,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨b,after⟩,snd,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp sep
    exact (taking y snd).trans (taking x fst)
  | cast =>
    rw [evaluate] at ok
    obtain ⟨⟨_,_⟩,get,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact taking sep get
  | repeatValue =>
    rw [evaluate] at ok
    obtain ⟨⟨_,_⟩,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact taking sep get
  | aggregate =>
    rw [evaluate] at ok
    obtain ⟨⟨_,_⟩,get,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact moves sep get

theorem instruction (sep : check d st = true) (ok : step mem st = some out) :
    out (.localSlot d) = mem (.localSlot d) := by
  cases st with
  | assign =>
    obtain ⟨dst,src⟩ := Bool.and_eq_true_iff.mp sep
    rw [step,assign] at ok
    obtain ⟨⟨_,_⟩,ran,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,sent⟩ := Option.bind_eq_some_iff.mp ok
    exact (writing dst sent).trans (evaluated src ran)
  | _ => exact kept (by exact sep) ok

theorem body (sep : steps.all (check d) = true) (ok : steps.foldlM step mem = some out) :
    out (.localSlot d) = mem (.localSlot d) := by
  induction steps generalizing mem with
  | nil => cases ok; rfl
  | cons st rest ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_,here,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp sep
    exact (ih last tail).trans (instruction first here)
theorem exit (safe : SafeDrop cleanup) (sep : exits d e = true)
    (ok : leave cleanup false mem e = some (pc,out)) :
    out (.localSlot d) = mem (.localSlot d) := by
  cases e with
  | ret =>
    rw [leave] at ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    rfl
  | drop =>
    obtain ⟨zero,apart⟩ := Bool.and_eq_true_iff.mp sep
    cases beq_iff_eq.mp zero
    rw [leave] at ok
    obtain ⟨_,moved,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact dropped safe apart moved
  | call | jump => cases ok; rfl
  | bool =>
    rcases branch ok with ⟨get,_⟩|⟨get,_⟩ <;> exact reading (by exact sep) get
  | switchInt =>
    obtain ⟨_,get,_⟩ := switch ok
    exact reading (by exact sep) get
  | check => exact reading (by exact sep) (asserted ok).2
  | abort => contradiction

def intact (d : Nat) (bb : BasicBlock) : Bool :=
  bb.body.all (check d) && exits d bb.exit &&
    match bb.exit with
    | .call inv .. => arguments d inv && separate d inv.dest
    | _ => true

/-- The only remaining question is whether the callee wrote back to
    the protected slot. Its argument moves and destination have already
    been checked for disjointness. -/
def Returns (mem : Heap) (inv : Invocation) (out : Heap) : Prop :=
  ∃ req after v, prepare mem inv = some (req,after) ∧
    HayateRustUllbcStore.write after inv.dest v = some out

theorem block_keeps (safe : SafeDrop cleanup)
    (sep : intact d bb = true)
    (calls : ∀ ⦃inv j u current out⦄, bb.exit = .call inv j u →
      HayateRustUllbcDriver.invoke h i bb.number s current inv = some (out,r.state,r.receipt) →
      Returns current inv out)
    (ok : block h cleanup i bb mem s = some r) :
    r.heap (.localSlot d) = mem (.localSlot d) := by
  obtain ⟨cur,after,ran,called,last⟩ := completed ok
  obtain ⟨before,off⟩ := Bool.and_eq_true_iff.mp sep
  obtain ⟨kept,leaves⟩ := Bool.and_eq_true_iff.mp before
  rw [exit safe leaves last,← body kept ran]
  cases term : bb.exit <;> rw [term] at called off
  case call =>
    obtain ⟨_,_,_,got,write⟩ := calls term called
    exact (writing (Bool.and_eq_true_iff.mp off).2 write).trans
      (moved (Bool.and_eq_true_iff.mp off).1 got)
  all_goals exact congrFun (Prod.mk.inj (Option.some.inj called)).1.symm _
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSlotEffects

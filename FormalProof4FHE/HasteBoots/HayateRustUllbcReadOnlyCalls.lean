module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSlotEffects

@[expose] public section
/-!
# Determine which completed Rust calls leave their arguments unchanged
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcReadOnlyCalls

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
open HayateRustSource (count sourceBody VecOp ResultOp siteHooks)
open HayateRustUllbcSlotEffects (Returns)
open HayateRustUllbcVectorSites (raw)
open HayateRustUllbcWriteback (paths reply_iff)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcCall (Reply prepared)
open HayateRustUllbcResultSites (external fn)
open HayateRustUllbcDriver (invoke answer)
open HayateRustUllbcStackReturn (at_site)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcDigestReturns (childAt)
open HayateRustUllbcStore (write)
open HayateRustUllbcEffects (effects)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d : Nat} {bb : BasicBlock} {e : End}
    {test : Operand} {val : Value} {inv : Invocation} {st : Step}
    {args : List Operand} {steps : List Step} {v : Datum} {xs : List Datum}
    {mem after post out : Heap} {s t : S} {h : Handler S} {r : Next S}
    {req : Request} {ev : Option Receipt} {pc : Option Nat} {cleanup : Dispose}
variable {fuel depth u : Nat} {op : VecOp} {ans : Reply}
    {p : Local} {orders : Order S} {env : Handler S} {eval : Eval}
/-- Allocation and reservation do not change elements in the vector model.
    A mutable borrow only writes if a later operation uses it to do so. -/
def reads : VecOp → Bool
  | .push | .clear => false
  | _ => true

def Quiet (eval : Eval) : Prop :=
  ∀ ⦃mem op vals reply⦄, eval mem op vals = some reply → reply.changes = []

def ordinary (i j : Nat) (inv : Invocation) : Bool :=
  !external (HayateRustUllbcInput.call inv) ||
    ((fn inv.func).isSome && inv.dest.direct.isSome) ||
    ((raw inv.func).any fun (_,op) => reads op) ||
    (HayateRustUllbcTableServices.raw inv.func).isSome ||
    ((childAt i j).any fun k => (paths k).isEmpty)

def check (i : Nat) (bb : BasicBlock) : Bool :=
  match bb.exit with
  | .call inv .. => ordinary i bb.number inv
  | _ => true

theorem vector (sel : reads op = true)
    (ran : HayateRustUllbcVectors.eval mem op xs = some ans) : ans.changes = [] := by
  unfold HayateRustUllbcVectors.eval at ran
  split at ran <;> try contradiction
  all_goals first
    | exact (HayateRustUllbcVectors.reads_slice ran).choose_spec.2.2
    | obtain ⟨_,_,_,_,_,rfl⟩ := HayateRustUllbcVectors.element_iff.mp ran; rfl
    | obtain ⟨_,_,_,rfl⟩ := HayateRustUllbcVectors.reservation ran; rfl
    | cases ran; rfl
    | split at ran <;> cases ran; rfl

theorem builtin (sel : external (HayateRustUllbcInput.call inv) = false)
    (ran : invoke h i j s mem inv = some (out,t,ev)) : Returns mem inv out := by
  rw [invoke] at ran
  obtain ⟨⟨req,after⟩,got,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨r,t',ev'⟩,reply,ran⟩ := Option.bind_eq_some_iff.mp ran
  have empty : r.changes = [] := by
    rw [answer,(prepared got).1] at reply
    obtain ⟨op,kind,ok⟩ := Option.bind_eq_some_iff.mp reply
    rw [kind] at sel
    cases op <;> try contradiction
    all_goals
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      rfl
  obtain ⟨v,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨changed,fx,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨result,write,eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq
  rw [empty] at fx
  cases fx
  exact ⟨_,_,_,got,write⟩
theorem private_call {lib : Imports S} (top : i < count)
    (hit : bb ∈ (sourceBody i).blocks) (term : bb.exit = .call inv j u)
    (sel : (childAt i bb.number).any (fun k => (paths k).isEmpty) = true)
    (ran : invoke (handler lib cleanup fuel depth)
      i bb.number s mem inv = some (out,t,ev)) : Returns mem inv out := by
  unfold childAt at sel
  cases eq : primary (siteHooks i bb.number) with
  | none => rw [eq] at sel; contradiction
  | some ref =>
    rw [eq,Option.bind_some] at sel
    cases fn : target i ref with
    | foreign => rw [fn] at sel; contradiction
    | body k =>
      rw [fn] at sel
      have clean : paths k = [] := List.isEmpty_iff.mp sel
      obtain ⟨req,after,_,_,changed,ans,prepared,ret⟩ := at_site top hit term eq fn ran
      have ok := (reply_iff.mp ret.frame.returned).2
      rw [clean] at ok
      have empty : ans.changes = [] :=
        (Option.some.inj (HayateRustUllbcWriteback.updates_iff.mpr ok)).symm
      have eff := ret.updates
      rw [empty] at eff
      cases eff
      exact ⟨_,_,_,prepared,ret.assigned⟩

theorem returns (quiet : Quiet eval) (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (sel : ordinary i bb.number inv = true)
    (ran : invoke (handler (libraryFor (helpers eval p) orders env) cleanup fuel depth)
      i bb.number s mem inv = some (out,t,ev)) : Returns mem inv out := by
  simp only [ordinary,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true] at sel
  rcases sel with (((internal|⟨res,dest⟩)|vec)|table)|body
  · exact builtin internal ran
  · obtain ⟨⟨d,op⟩,found⟩ := Option.isSome_iff_exists.mp res
    obtain ⟨slot,dst⟩ := Option.isSome_iff_exists.mp dest
    obtain ⟨_,_,got,_,_,_,write⟩ :=
      HayateRustUllbcResultCall.executed top hit term found dst ran
    exact ⟨_,_,_,got,write⟩
  · cases e : raw inv.func with
    | none => rw [e] at vec; contradiction
    | some pair =>
      obtain ⟨d,op⟩ := pair
      rw [e] at vec
      obtain ⟨_,_,_,_,got,ok,fx,write,_⟩ :=
        HayateRustUllbcVectors.executed top hit term e ran
      rw [vector (op := op) vec ok] at fx
      cases fx
      exact ⟨_,_,_,got,write⟩
  · obtain ⟨⟨_,_⟩,found⟩ := Option.isSome_iff_exists.mp table
    obtain ⟨_,_,_,_,got,ok,fx,write,_⟩ :=
      HayateRustUllbcTableServices.executed top hit term found ran
    rw [quiet ok] at fx
    cases fx
    exact ⟨_,_,_,got,write⟩
  exact private_call top hit term body ran

theorem keeps (safe : SafeDrop cleanup) (quiet : Quiet eval)
    (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (sep : HayateRustUllbcSlotEffects.intact d bb = true) (sel : check i bb = true)
    (ran : block (handler (libraryFor (helpers eval p) orders env) cleanup fuel depth)
      cleanup i bb mem s = some r) : r.heap (.localSlot d) = mem (.localSlot d) := by
  refine HayateRustUllbcSlotEffects.block_keeps safe sep ?_ ran
  intro inv j u cur out term ok
  rw [check,term] at sel
  exact returns quiet top hit term sel ok
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcReadOnlyCalls

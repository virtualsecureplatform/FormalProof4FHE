module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceDispatches
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoans

@[expose] public section
/-! Track only scalar values and discriminants that can be read. A move through an alias can invalidate a local or inner field without creating a spurious branch value. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model)
open HayateRustRun (Run Effects)
open HayateRustAccepted (Surface)
open HayateRustUllbc
open HayateRustUllbcProjection (Code Hook compile statements terminator)
open HayateRustUllbcValidation (blockOK table hookOK endOK)
open HayateRustMir (Block Register SiteRef)
open HayateRustOperands (Normal)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 42000
set_option exponentiation.threshold 1024

namespace MachineCode
variable {α S : Type} {i j : Nat} {raw : BasicBlock} {b : Block} {m : Model α} {fx : Effects α S}
    {a : Call α} {s : Surface} {x y : S}
open HayateRustUllbcHeap (Datum Heap Address Root operand read)
open HayateRustUllbcCall (Function Request Reply prepare resolve)
open HayateRustUllbcEffects (effects Change)
open HayateRustUllbcStore (write replace store root_eq)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcEval (tagOrBits unsigned)
open HayateRustUllbcExit (Dispose)
variable {k d n u fuel depth : Nat} {inv : Invocation} {req : Request} {ref : SiteRef}
    {mem tail post after : Heap} {v val : Datum} {xs : List Datum} {ans : Reply}
    {cleanup : Dispose} {pc : Option Nat} {op : ResultOp}
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcStore (rebuild away)
variable {slot : Root} {r : Register} {ptr : HayateRustUllbcHeap.Address} {src : Place} {arg : HayateRustUllbc.Operand}
    {args : List HayateRustUllbc.Operand} {tag : Nat} {rhs : HayateRustUllbc.Value} {st : HayateRustUllbc.Step} {ss : List HayateRustUllbc.Step}

/-- Vacant locals impose no constraint. This also applies to pointers
and products, which cannot directly supply a branch tag. -/
def Tracks (mem : Heap) (r : Register) :=
  ∀ d n, tagOrBits (mem (.localSlot d)) = some n → r d = n

def Stable (mem after : Heap) :=
  ∀ d n, tagOrBits (after (.localSlot d)) = some n → tagOrBits (mem (.localSlot d)) = some n

theorem Stable.refl (mem : Heap) : Stable mem mem := fun _ _ h => h

theorem Stable.trans (one : Stable mem after) (two : Stable after post) : Stable mem post :=
  fun d n h => one d n (two d n h)

theorem Tracks.keep (tr : Tracks mem r) (ok : Stable mem after) : Tracks after r :=
  fun d n h => tr d n (ok d n h)

def observe (mem : Heap) (d : Nat) := (tagOrBits (mem (.localSlot d))).getD 0

theorem start (mem : Heap) : Tracks mem (observe mem) := by
  intro d n h
  rw [observe,h]
  rfl

theorem Tracks.update (tr : Tracks mem r) (d n : Nat)
    (away : ∀ j, j ≠ d → ∀ k, tagOrBits (after (.localSlot j)) = some k →
      tagOrBits (mem (.localSlot j)) = some k)
    (here : ∀ k, tagOrBits (after (.localSlot d)) = some k → n = k) :
    Tracks after (HayateRustMir.set r d n) := by
  intro j k h
  by_cases eq : j = d
  · subst j
    rw [HayateRustMir.set,ite_eq_left rfl]
    exact here k h
  rw [HayateRustMir.set,ite_eq_right eq]
  exact tr j k (away j eq k h)

theorem Tracks.reset (tr : Tracks mem r) (stable : Stable mem after) (d : Nat) :
    Tracks after (HayateRustMir.set r d (observe after d)) :=
  tr.update d _ (fun j _ => stable j) (by intro k h;rw [observe,h];rfl)

theorem rebuilt {form : HayateRustUllbc.Field} (fields : v.fields form = some xs) (k : Nat) (val : Datum) :
    tagOrBits (rebuild form (xs.set k val)) = tagOrBits v := by
  cases form with
  | tuple => cases v <;> first | rfl | contradiction
  | adt id variant =>
    cases v <;> try contradiction
    rw [Datum.fields] at fields
    split at fields
    · rename_i h
      rcases h with ⟨rfl,rfl⟩
      rename_i _ variant _
      cases variant <;> rfl
    contradiction

/-- A change to a subobject cannot change an object's discriminant.
Only replacement of an entire root needs a condition on its new tag. -/
theorem cell_store (loc : Root) (ok : store mem ptr v = some after)
    (direct : ptr = .root loc → ∀ n,
      tagOrBits v = some n → tagOrBits (mem loc) = some n) :
    ∀ n, tagOrBits (after loc) = some n → tagOrBits (mem loc) = some n := by
  induction ptr generalizing v with
  | root q =>
    cases q <;> simp only [store,Option.some.injEq] at ok <;> try contradiction
    all_goals
      cases ok
      intro n h
      unfold replace at h
      split at h
      · rename_i eq
        exact direct (congrArg HayateRustUllbcHeap.Address.root eq.symm) n h
      exact h
  | field a form k ih =>
    rw [store] at ok
    obtain ⟨obj,got,run⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,fields,step⟩ := Option.bind_eq_some_iff.mp run
    split at step
    · apply ih step
      rintro rfl n h
      rw [rebuilt fields] at h
      rw [HayateRustUllbcHeap.Address.load] at got
      rwa [present got]
    contradiction
  | element a k ih =>
    rw [store] at ok
    obtain ⟨obj,_,run⟩ := Option.bind_eq_some_iff.mp ok
    cases obj <;> try contradiction
    all_goals
      simp only at run
      split at run
      · exact ih run (by intros;contradiction)
      contradiction
  | slice a n ih =>
    cases v <;> try contradiction
    rw [store] at ok
    obtain ⟨obj,_,step⟩ := Option.bind_eq_some_iff.mp ok
    cases obj <;> try contradiction
    all_goals
      simp only at step
      split at step <;> first | contradiction | exact ih step (by intros;contradiction)
  | staticText | metadata => contradiction

theorem stable_store (ok : store mem ptr v = some after)
    (direct : ∀ d, ptr = .root (.localSlot d) → ∀ n,
      tagOrBits v = some n → tagOrBits (mem (.localSlot d)) = some n) :
    Stable mem after :=
  fun d => cell_store (.localSlot d) ok (direct d)

theorem clear (mem : Heap) (d : Nat) : Stable mem (replace mem (.localSlot d) .vacant) := by
  apply stable_store (ptr := .root (.localSlot d)) (v := .vacant) rfl
  intros
  contradiction

theorem moved (ok : take mem arg = some (v,after)) : Stable mem after := by
  cases arg with
  | move p =>
    rw [take] at ok
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,changed,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    obtain ⟨addr,_,wrote⟩ := Option.bind_eq_some_iff.mp changed
    exact stable_store wrote (by intros;contradiction)
  | copy p =>
    obtain ⟨rfl,_⟩ := HayateRustUllbcMove.copied ok
    exact .refl _
  | lit val t =>
    cases ok
    exact .refl _

theorem movedAll (ok : takeAll mem args = some (xs,after)) : Stable mem after := by
  induction args generalizing xs mem with
  | nil =>
    cases ok
    exact .refl _
  | cons x rest ih =>
    obtain ⟨v,t,ys,head,tail,_⟩ := HayateRustUllbcMove.cons ok
    exact (moved head).trans (ih tail)

theorem prepared (got : prepare mem inv = some (req,after)) : Stable mem after := by
  obtain ⟨_,_,cur,func,args⟩ := HayateRustUllbcCall.prepared got
  refine Stable.trans ?_ (movedAll args)
  cases req
  cases e : inv.func <;> rw [e,resolve] at func <;> try cases func;exact .refl _
  obtain ⟨⟨v,_⟩,got,eq⟩ := Option.bind_eq_some_iff.mp func
  cases v <;> try contradiction
  cases eq
  exact moved got

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

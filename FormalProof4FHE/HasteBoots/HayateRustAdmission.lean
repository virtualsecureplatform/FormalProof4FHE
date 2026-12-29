module
public import FormalProof4FHE.HasteBoots.HayateRustDeferred
public import FormalProof4FHE.HasteBoots.HayateRustRoles

@[expose] public section
/-!
# The submitted arguments of the two deferred calls

All accepted inner verifiers take the layout-aware branch on the
rotation side under the public lifted schedule. The switching side
passes no layouts. Both inputs have a nonempty registry and at least
one commitment.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustAdmission

open HayateRustCalls HayateRustRun HayateRustFlow HayateRustChain HayateRustSource
open HayateRustDispatch (Configured)
open HayateRustEntry (Accepted Entry)
open HayateRustRoles (mainSlot keySlot keyId singleGate)
open HayateRustDeferred
open HayateRustOrdinary (leaf)

set_option maxHeartbeats 4100000
set_option maxRecDepth 30000

variable {α S : Type} {m : Model α} {a d : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool} {fx : Effects α S} {x y : S}

theorem nonempty (h : Record library m dispatch.id a r t) :
    0 < (a.arg 2).len ∧ 0 < (a.arg 3).len := by
  have tests := dispatch.tests (f := fun g => g.admits (eval m a r g.expr).tag) h.control
  have roots : ((a.arg 2).len == 0) = false := by
    have ok := tests 1 (by decide) ⟨5,7,.length (.arg 2),false,[0]⟩ rfl
    simpa [Guard.admits,eval,Value.tag,beq_iff_eq] using ok
  have stages : ((a.arg 3).len == 0) = false := by
    have ok := tests 3 (by decide) ⟨7,10,.length (.arg 3),false,[0]⟩ rfl
    simpa [Guard.admits,eval,Value.tag,beq_iff_eq] using ok
  exact ⟨Nat.pos_of_ne_zero (by simpa using roots),Nat.pos_of_ne_zero (by simpa using stages)⟩

def Entered (m : Model α) (b : Bool) (params proof : Value α) :=
  ∃ d, Accepted m dispatch.id d ∧ d.arg 0 = params ∧ d.arg 5 = proof ∧
     (d.arg 4).tag = b.toNat

theorem lifted (ok : Accepted m liftEntryTrait.id a) :
    Entered m true (a.arg 0) (a.arg 5) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨b,⟨_,_,bs⟩,pass⟩ := h.one 0 1 rfl
  have impl : Accepted m liftEntry.id b := pass
  obtain ⟨_,j⟩ := impl.required
  obtain ⟨d,⟨_,_,ds⟩,acc⟩ := j.one 0 1 rfl
  have someArg : d.arg 4 = .variant 1 [b.arg 4] := ds.2.2.2.1
  exact ⟨d,acc,ds.1.trans bs.1,ds.2.2.2.2.1.trans bs.2.2.2.2.1,by rw [someArg];rfl⟩

theorem plain (ok : Accepted m plainEntryTrait.id a) :
    Entered m false (a.arg 0) (a.arg 4) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨b,⟨_,_,bs⟩,pass⟩ := h.one 0 1 rfl
  have impl : Accepted m plainEntry.id b := pass
  obtain ⟨_,j⟩ := impl.required
  obtain ⟨d,⟨_,_,ds⟩,acc⟩ := j.one 0 1 rfl
  have noneArg : d.arg 4 = .variant 0 [] := ds.2.2.2.1
  exact ⟨d,acc,ds.1.trans bs.1,ds.2.2.2.2.1.trans bs.2.2.2.1,by rw [noneArg];rfl⟩

def site : Entry → Nat
  | .direct16 => 21
  | .batch => 14
  | .general17 => 19

theorem required (kind : Entry) (h : Record library m kind.inner a r t)
    (rotation : Configured true ((a.arg 0).get 0)) :
    ∃ e ∈ t, e.letter = site kind := by
  have lifted : (((a.arg 0).get 0).get 7).tag = 1 := rotation.scheme
  cases kind
  · apply direct.layouts
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ h.control
    intro g _ ok
    unfold direct.lifting
    split
    next eq => simpa only [eq,eval,lifted] using ok
    · rfl
  · apply fused.layouts
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ h.control
    intro g _ ok
    unfold fused.lifting
    split
    next eq => simpa only [eq,eval,lifted] using ok
    · rfl
  · apply prefixed.layouts
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ h.control
    intro g _ ok
    unfold prefixed.lifting
    split
    next eq => simpa only [eq,eval,lifted] using ok
    · rfl

theorem main (kind : Entry) (ok : Accepted m kind.inner a)
    (rotation : Configured true ((a.arg 0).get 0)) :
    Entered m true ((a.arg 0).get 0) ((a.arg 3).get (mainSlot kind)) := by
  obtain ⟨r,t,tr⟩ := ok.record
  obtain ⟨e,mem,eq⟩ := required kind tr rotation
  obtain ⟨_,bound,accepted⟩ := tr.each e mem
  rw [eq] at bound accepted
  obtain ⟨_,_,args⟩ := bound
  have call : Accepted m liftEntryTrait.id e.data := by cases kind <;> exact accepted
  have arg : e.data.arg 0 = (a.arg 0).get 0 := by cases kind <;> exact args.1
  have proof : e.data.arg 5 = (a.arg 3).get (mainSlot kind) := by
    cases kind
    all_goals exact args.2.2.2.2.1
  rw [← arg,← proof]
  exact lifted call

theorem switching (single : Bool) (ok : Accepted m (keyId single) a) :
    Entered m false ((a.arg 1).get 0) ((a.arg 6).get 5) := by
  obtain ⟨_,h⟩ := ok.required
  cases single
  · obtain ⟨d,⟨_,_,ds⟩,pd⟩ := h.one 12 15 rfl
    have eq : d.arg 0 = (a.arg 1).get 0 := ds.1
    have msg : d.arg 4 = (a.arg 6).get 5 := ds.2.2.2.1
    rw [← eq,← msg]
    exact plain pd
  · obtain ⟨d,⟨_,_,ds⟩,pd⟩ := h.one 13 16 rfl
    have eq : d.arg 0 = (a.arg 1).get 0 := ds.1
    have msg : d.arg 4 = (a.arg 6).get 5 := ds.2.2.2.1
    rw [← eq,← msg]
    exact plain pd

theorem both (kind : Entry) (ok : Accepted m kind.inner a)
    (rotation : Configured true ((a.arg 0).get 0)) :
    Entered m true ((a.arg 0).get 0) ((a.arg 3).get (mainSlot kind)) ∧
    Entered m false (((a.arg 0).get 8).get 0) (((a.arg 3).get (keySlot kind)).get 5) := by
  obtain ⟨c,passed,params,_,proof,_⟩ := HayateRustRoles.switching kind ok
  have key := switching (singleGate kind) passed
  rw [params,proof] at key
  exact ⟨main kind ok rotation,key⟩

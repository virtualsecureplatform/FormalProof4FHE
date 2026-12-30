module
public import FormalProof4FHE.HasteBoots.HayateSwitchTablesEntries
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeNativePublish

@[expose] public section
/-! Evaluate the ArcSwap publication closure on an arbitrary immutable
snapshot, including a second lookup before generating a table. Keep
the cloned vector in its Rust local and the list in the semantic state. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Plans
open NativeFields
open ConcreteNTTLimbArithmetic (Limb)
open ConcreteNTTGoldPlan (Plan)
open ConcreteNTTGoldTable (Table newTable)
open ConcreteNTTGoldCache (State getRoot getTable)
open ConcreteNTTCacheLookup (lookup)
open Source.Code (Entry Path Total)

namespace Tables
open ConcreteNTTGoldCache (Publication publish initTable)

def append (s : State) (d : ℕ) (t : Table) : State :=
  {s with tables := s.tables ++ [(d,t)]}

def store (m : Cache) (p : ℕ) (v : V) : Reply Data State :=
  match m.slots p,v.field 0,unpack (v.field 1) with
  | .vector _ _,.word d,some t =>
    let next := append m.state d t
    some (.absent,{m.write p (vector table next.tables) with state := next})
  | _,_,_ => none

def updater : VM :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 663,[v] | 664,[v] | 610,[v] | 668,[v] => some (v,m)
    | 611,[.vector n f] => some (.iter n f 0,m)
    | 665,[.ptr p,cap] => test Code.mergeCompare m p cap
    | 666,[.word d] => (generate d).map (·,m)
    | 667,[.data 0 f] => some (f 0,m)
    | 669,[.ptr p,v] => store m p v
    | _,_ => none⟩

variable (s : State) (d : ℕ)

def input := args d (vector table s.tables)

def proposal :=
  Code.eval updater Code.storeTable (5+8) (input s d) s

def decision (b : Bool) : Frame :=
  ⟨10,[(1,ok (.word d)),(4,vector table s.tables),(8,.flag b)],s⟩

theorem recheck : (decision s d (lookup s.tables d).isSome).has
    (Code.invoke updater Code.storeTable 5 (input s d) s) := by
  let m := Code.before updater Code.storeTable 4 (input s d) s
  have cmp : predicate Code.mergeCompare (m.slots 14) d :=
    compare_eq _ (Or.inr (Or.inr (Or.inr rfl))) rfl
  change (decision s d _).has
    (Code.resume 8 10 (test Code.mergeCompare m 10 (m.slots 14)))
  rw [test_eq _ _ _ _ s.tables d cmp rfl]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def published (result : Publication) : Option (V × State) :=
  match result with
  | .published xs => some (vector table xs,{s with tables := xs})
  | _ => none

attribute [local irreducible] newTable generate

theorem proposal_eq (hd : d < 64) :
    proposal s d = published s (publish d s.tables) := by
  have h := recheck s d
  rw [proposal,Code.eval,Code.invoke_add,publish]
  cases e : lookup s.tables d with
  | some t =>
    rw [e] at h
    obtain ⟨b,hb⟩ := Entry.restart h
    rw [hb]
    rfl
  | none =>
    rw [e] at h
    obtain ⟨b,hb⟩ := Entry.restart h
    let m := (decision s d false).before updater Code.storeTable b 1
    have step : updater.run Code.storeTable ((decision s d false).start b) 2 =
        Code.resume 17 14 ((generate d).map (·,m)) := rfl
    rw [hb,show (8 : ℕ) = 2+6 from rfl,Machine.run_add,Option.isSome_none,step,generate_eq hd]
    cases newTable d with
    | created t =>
      change some (vector table (append s d ⟨Words.word t.root.val,t.plan⟩).tables,
        append s d ⟨Words.word t.root.val,t.plan⟩) = _
      rw [Words.word_val]
      rfl
    | tableError => rfl
    | assertionFailure => rfl
    | indexFailure => rfl

end Tables

end Plans
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

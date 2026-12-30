module
public import FormalProof4FHE.HasteBoots.HayateSwitchTablesTicket

@[expose] public section
/-! Run init_ntt_table with the actual presence check and publication
callback. The successful update uses the current snapshot. The ticket
theorems separately cover retries against stale versions. -/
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

def baseCalls (cold : Bool) : Calls Data State := fun id xs m =>
  match id,xs with
  | 606,[.custom .store,cap] => (getOrInit Code.initGet cold m.state cap).map (·,m)
  | 632,[.custom .store,cap] => (getOrInit Code.initStore cold m.state cap).map (·,m)
  | 607,[.custom .store] => some (vector table m.state.tables,m)
  | 608,[v] | 609,[v] | 610,[v] => some (v,m)
  | 611,[.vector n f] => some (.iter n f 0,m)
  | _,_ => none

def rcu (s : State) (d : ℕ) (m : Cache) :=
  (proposal s d).map fun out => (vector table s.tables,{m with state := out.2})

def initVM (cold : Bool) : VM :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 633,[.ptr p,cap] => test Code.initCompare m p cap
    | 634,[.custom .store,cap] => do
      let .word d := cap.field 0 | none
      rcu m.state d m
    | _,_ => baseCalls cold id xs m⟩

variable (cold : Bool) (s : State) (d : ℕ)

def acquiring : Frame :=
  ⟨2,[(1,.word d),(2,.custom .store)],s⟩

def tested (b : Bool) : Frame :=
  ⟨12,[(1,.word d),(2,.custom .store),(6,.flag b)],s⟩

def init :=
  Code.eval (initVM cold) Code.initTable (7+6) [.word d] s

theorem opened : (acquiring s d).has
    (Code.invoke (initVM cold) Code.initTable 1 [.word d] s) := by
  let m := Code.before (initVM cold) Code.initTable 0 [.word d] s
  change (acquiring s d).has (Code.resume 2 2
    ((getOrInit Code.initStore cold s (m.slots 5)).map (·,m)))
  rw [getOrInit_eq _ (Or.inr rfl)]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem checked : (tested s d (lookup s.tables d).isSome).has
    (Code.invoke (initVM cold) Code.initTable 7 [.word d] s) := by
  obtain ⟨b,h⟩ := Entry.restart (opened cold s d)
  rw [show 7 = 1+6 from rfl,Code.invoke_add,h]
  let m := (acquiring s d).before (initVM cold) Code.initTable b 5
  have cmp : predicate Code.initCompare (m.slots 18) d :=
    compare_eq _ (Or.inr (Or.inr (Or.inl rfl))) rfl
  change (tested s d _).has (Code.resume 6 12 (test Code.initCompare m 8 (m.slots 18)))
  rw [test_eq _ _ _ _ s.tables d cmp rfl]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def initialized : ConcreteNTTGoldCache.Outcome Unit → Option (V × State)
  | .success _ t => some (ok .absent,t)
  | _ => none

def unitResult (v : V) : V :=
  match v with
  | .data 0 _ => ok .absent
  | other => other

def prepare := (init cold s d).map (fun r => (unitResult r.1,r.2))

attribute [local irreducible] proposal publish newTable

theorem prepare_eq (hd : d < 64) : prepare cold s d = initialized (initTable d s) := by
  have h := checked cold s d
  rw [prepare,init,Code.eval,Code.invoke_add,initTable]
  cases e : lookup s.tables d with
  | some t =>
    rw [e] at h
    obtain ⟨b,hb⟩ := Entry.restart h
    rw [hb]
    rfl
  | none =>
    rw [e] at h
    obtain ⟨b,hb⟩ := Entry.restart h
    let vm := initVM cold
    let m := (tested s d false).before vm Code.initTable b 2
    have step : vm.run Code.initTable ((tested s d false).start b) 3 =
        Code.resume 20 19 (rcu s d m) := rfl
    rw [hb,show (6 : ℕ) = 3+3 from rfl,Machine.run_add,Option.isSome_none,step,rcu,
      proposal_eq _ _ hd]
    cases publish d s.tables <;> rfl

end Tables

end Plans
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

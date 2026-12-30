module
public import FormalProof4FHE.HasteBoots.HayateSwitchTablesInit
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeNativeGet

@[expose] public section
/-! Execute the table reader on a snapshot. A miss calls the setup
body and then loads the published vector again using the second set
of search and clone callbacks. -/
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

def install (s : State) (d : ℕ) (m : Cache) :=
  (prepare false s d).map fun r => (r.1,{m with state := r.2})

def reader (cold : Bool) : VM :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 612,[.ptr p,cap] => advance m p Code.firstCompare cap
    | 613,[v,cap] => (copy Code.firstClone cap v).map (·,m)
    | 614,[.word d] => install m.state d m
    | 615,[v] => (branch v).map (·,m)
    | 616,[.data 1 f] => some (err (f 0),m)
    | 617,[.custom .store] => some (.present (.custom .store),m)
    | 618,[.data 1 f] | 621,[.data 1 f] => some (f 0,m)
    | 619,[.ptr p,cap] => advance m p Code.nextCompare cap
    | 620,[v,cap] => (copy Code.nextClone cap v).map (·,m)
    | _,_ => baseCalls cold id xs m⟩

variable (cold : Bool) (s : State) (d : ℕ)

def first (v : V) : Frame :=
  ⟨13,[(1,.word d),(6,v),(17,vector table s.tables)],s⟩

def reloaded : Frame :=
  ⟨34,[(1,.word d),(32,.custom .store)],s⟩

def second (v : V) : Frame :=
  ⟨44,[(37,v),(48,vector table s.tables)],s⟩

theorem enter : (acquiring s d).has
    (Code.invoke (reader cold) Code.getTable 1 [.word d] s) := by
  let m := Code.before (reader cold) Code.getTable 0 [.word d] s
  change (acquiring s d).has (Code.resume 2 2
    ((getOrInit Code.initGet cold s (m.slots 5)).map (·,m)))
  rw [getOrInit_eq _ (Or.inl rfl)]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem lookup_first : (first s d (selected (lookup s.tables d))).has
    (Code.invoke (reader cold) Code.getTable 8 [.word d] s) := by
  obtain ⟨b,h⟩ := Entry.restart (enter cold s d)
  let vm := reader cold
  let e := acquiring s d
  let m := e.before vm Code.getTable b 5
  let f := entries table s.tables
  let cap := m.slots 19
  have cmp : predicate Code.firstCompare cap d := compare_eq _ (Or.inl rfl) rfl
  have step : vm.run Code.getTable (e.start b) 6 =
      Code.resume 7 12 ((find Code.firstCompare s.tables.length f cap).map
        (fun r => (r.1,m.write 9 (.iter s.tables.length f r.2)))) := rfl
  rw [find_eq table _ cmp] at step
  rw [show 8 = 1+(6+1) from rfl,Code.invoke_add,h,Machine.run_add,step]
  cases lookup s.tables d <;> exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem lookup_second : Path (reader cold) Code.getTable (reloaded s d) 7
    (second s (selected (lookup s.tables d))) := by
  intro b
  let vm := reader cold
  let e := reloaded s d
  let m := e.before vm Code.getTable b 5
  let f := entries table s.tables
  let cap := m.slots 50
  have cmp : predicate Code.nextCompare cap d := compare_eq _ (Or.inr (Or.inl rfl)) rfl
  have step : vm.run Code.getTable (e.start b) 6 =
      Code.resume 38 43 ((find Code.nextCompare s.tables.length f cap).map
        (fun r => (r.1,m.write 40 (.iter s.tables.length f r.2)))) := rfl
  rw [find_eq table _ cmp] at step
  rw [show 7 = 6+1 from rfl,Machine.run_add,step]
  cases lookup s.tables d <;> exact ⟨rfl,rfl,rfl,rfl,trivial⟩

end Tables

end Plans
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

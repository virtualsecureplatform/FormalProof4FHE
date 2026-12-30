module
public import FormalProof4FHE.HasteBoots.HayateSwitchTablesFind

@[expose] public section
/-! Compare every normal table return with the original getTable
transition, including the persistent state and failed unwrap paths. -/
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

def extract (v : V) (s : State) : Option (Table × State) :=
  match v with
  | .data 0 f => (unpack (f 0)).map (·,s)
  | _ => none

def response : Progress Data State → Option (Table × State)
  | .returned v s => extract v s
  | _ => none

def answer : ConcreteNTTGoldCache.Outcome Table → Option (Table × State)
  | .success t u => some (t,u)
  | _ => none

variable (cold : Bool) (s : State) (d : ℕ)

attribute [local irreducible] table unpack

def get :=
  (Code.eval (reader cold) Code.getTable (8+20) [.word d] s).bind (fun x => extract x.1 x.2)

theorem get_response : get cold s d =
    response (Code.invoke (reader cold) Code.getTable (8+20) [.word d] s) := by
  unfold get Code.eval
  cases Code.invoke (reader cold) Code.getTable (8+20) [.word d] s <;> rfl

def good : V → Bool
  | .data 0 _ => true
  | _ => false

theorem returned (p : Progress Data State) (v : V) (t : Table) (r : p = .returned v s)
    (ok : good v = true) (val : v.field 0 = table t) : response p = some (t,s) := by
  rw [r]
  cases v <;> try cases ok
  rename_i tag fields
  cases tag with
  | succ => cases ok
  | zero =>
    change fields 0 = table t at val
    change (unpack (fields 0)).map (·,s) = _
    rw [val,unpack_table]
    rfl

theorem hit (t : Table) (b : Bank Data) :
    response ((reader cold).run Code.getTable ((first s d (.present (table t))).start b) 20) =
      some (t,s) := by
  let e := first s d (.present (table t))
  let m := e.before (reader cold) Code.getTable b 4
  rw [show (20 : ℕ) = 5+15 from rfl,Machine.run_add]
  have h : (reader cold).run Code.getTable (e.start b) 5 = .returned (m.slots 0) s := rfl
  rw [h,Machine.returned]
  exact returned s _ (m.slots 0) t rfl rfl rfl

def after (s : State) (d : ℕ) : Option (Table × State) :=
  (lookup s.tables d).map (·,s)

theorem second_return (u : Option Table) (b : Bank Data) :
    response ((reader cold).run Code.getTable ((second s (selected u)).start b) 4) =
      u.map (·,s) := by
  cases u with
  | none => rfl
  | some t =>
    let e := second s (selected (some t))
    let m := e.before (reader cold) Code.getTable b 3
    exact returned s _ (m.slots 0) t rfl rfl rfl

theorem retry (b : Bank Data) :
    response ((reader cold).run Code.getTable ((reloaded s d).start b) 11) = after s d := by
  obtain ⟨c,h⟩ := Entry.restart (lookup_second cold s d b)
  rw [show 11 = 7+4 from rfl,Machine.run_add,h]
  exact second_return cold s _ c

def finish : ConcreteNTTGoldCache.Outcome Unit → Option (Table × State)
  | .success _ t => after t d
  | _ => none

attribute [local irreducible] prepare initTable getTable

theorem stopped (vm : VM) (p : Body) (n : ℕ) : vm.run p .stopped n = .stopped := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Machine.run,ih]; rfl

theorem miss (hd : d < 64) (b : Bank Data) :
    response ((reader cold).run Code.getTable ((first s d .absent).start b) 20) =
      finish d (initTable d s) := by
  let vm := reader cold
  let e := first s d .absent
  let m := e.before vm Code.getTable b 3
  have step : vm.run Code.getTable (e.start b) 4 =
      Code.resume 26 22 (install s d m) := rfl
  rw [show 20 = 4+16 from rfl,Machine.run_add,step,install,prepare_eq _ _ _ hd]
  cases initTable d s with
  | success _ t =>
    have h : (reloaded t d).has (vm.run Code.getTable
        (Code.resume 26 22 (some (ok .absent,{m with state := t}))) 5) :=
      ⟨rfl,rfl,rfl,rfl,trivial⟩
    obtain ⟨c,hc⟩ := Entry.restart h
    rw [show 16 = 5+11 from rfl,Machine.run_add]
    change response (vm.run Code.getTable (vm.run Code.getTable
      (Code.resume 26 22 (some (ok .absent,{m with state := t}))) 5) 11) = _
    rw [hc]
    exact retry cold t d c
  | tableError | assertionFailure | indexFailure =>
    simp only [initialized,Option.map_none,Code.resume,stopped,response,finish]

theorem get_eq (hd : d < 64) : get cold s d = answer (getTable d s) := by
  have start := lookup_first cold s d
  rw [get_response,Code.invoke_add,getTable]
  cases e : lookup s.tables d with
  | some t =>
    rw [e] at start
    obtain ⟨b,h⟩ := Entry.restart start
    rw [h]
    exact hit cold s d t b
  | none =>
    rw [e] at start
    obtain ⟨b,h⟩ := Entry.restart start
    rw [h,selected,miss cold s d hd]
    cases initTable d s with
    | success _ t =>
      simp only [finish,after]
      cases lookup t.tables d <;> rfl
    | tableError => rfl
    | assertionFailure => rfl
    | indexFailure => rfl

theorem get_iff (hd : d < 64) (t : Table) (u : State) :
    get cold s d = some (t,u) ↔ getTable d s = .success t u := by
  rw [get_eq _ _ _ hd]
  cases getTable d s <;> simp only [answer,Option.some.injEq,Prod.mk.injEq,
    ConcreteNTTGoldCache.Outcome.success.injEq,reduceCtorEq]

end Tables

end Plans
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

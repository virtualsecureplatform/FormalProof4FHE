module
public import FormalProof4FHE.HasteBoots.HayateSwitchPlanSearch
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePlanRoot

@[expose] public section
/-! Access the root mutex and the retained table snapshot. Either
OnceLock may be uninitialized when its semantic list is empty. A
poisoned mutex executes the Rust recovery closure on the same guard. -/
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

def limb (x : Limb) : V := .word x.val

def initCall : Action
  | 236,[] => some (vector limb [])
  | 237,[v] => some v
  | _,_ => none

def recoverCall : Action
  | 240,[v] => some v
  | _,_ => none

def initRoots (cap : V) :=
  Code.evaluate (Code.plain initCall) Code.rootInit 3 [cap,.absent]

def recover (cap v : V) :=
  Code.evaluate (Code.plain recoverCall) Code.rootPoison 2 [cap,.pair v .empty]

theorem initRoots_eq (cap : V) : initRoots cap = some (vector limb []) := rfl
theorem recover_eq (cap v : V) : recover cap v = some v := rfl

structure Access where
  cold : Bool
  poisoned : Bool
  missing : Bool

def fresh : Access := ⟨true,false,true⟩

def opened (a : Access) (s : State) (cap : V) : Option V :=
  if a.cold && s.roots.isEmpty then initRoots cap else some (vector limb s.roots)

def lock (a : Access) (v : V) := if a.poisoned then err v else ok v

def guarded (cap : V) : V → Option V
  | .data 0 f => some (f 0)
  | .data 1 f => recover cap (f 0)
  | _ => none

def retained (a : Access) (s : State) : V :=
  if a.missing && s.tables.isEmpty then .absent else .present (vector table s.tables)

def continueWith (d : ℕ) : V → Option V
  | .data 0 _ => some .absent
  | .data 1 f => search d (f 0)
  | _ => none

theorem opened_eq (a : Access) (s : State) (cap : V) :
    opened a s cap = some (vector limb s.roots) := by
  rw [opened]
  cases a.cold <;> cases s.roots <;> rfl

theorem guarded_eq (a : Access) (v cap : V) :
    guarded cap (lock a v) = some v := by
  rw [lock]
  cases a.poisoned <;> rfl

theorem continue_eq (d : ℕ) (a : Access) (s : State) :
    continueWith d (retained a s) = some (selected (lookup s.tables d)) := by
  rw [retained]
  split
  · rename_i h
    have e : s.tables = [] := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp h).2
    rw [e]
    rfl
  · exact search_eq d s.tables

def insert (s : State) (d : ℕ) (x : Limb) : State :=
  {s with roots := s.roots ++ [(d,x)]}

def push (m : Locals Data State) (p : ℕ) (v : V) : Reply Data State :=
  match m.slots p,v.field 0,v.field 1 with
  | .vector _ _,.word d,.word x =>
    let next := insert m.state d (Words.word x)
    some (.absent,{m.write p (vector limb next.roots) with state := next})
  | _,_,_ => none

def rootVM (a : Access) : Machine Data State :=
  ⟨constants,fun id xs m =>
    match id,xs with
    | 182,[.custom .roots,cap] => (opened a m.state cap).map (·,m)
    | 183,[v] => some (lock a v,m)
    | 184,[v,cap] => (guarded cap v).map (·,m)
    | 185,[v] | 186,[v] | 191,[v] => some (v,m)
    | 187,[.vector n f] => some (.iter n f 0,m)
    | 188,[.ptr p,cap] => advance m p Code.rootCompare cap
    | 189,[.custom .tables] => some (retained a m.state,m)
    | 190,[v,cap] => do
      let .word d := cap.field 0 | none
      (continueWith d v).map (·,m)
    | 192,[v] => (rootOf v).map (·,m)
    | 193,[.word d] => (generate d).map (·,m)
    | 194,[v] => (branch v).map (·,m)
    | 195,[.data 1 f] => some (err (f 0),m)
    | 196,[.ptr p] => some (.ptr p,m)
    | 197,[.ptr p,v] => push m p v
    | _,_ => none⟩

end Plans
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

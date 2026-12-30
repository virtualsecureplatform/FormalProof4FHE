module
public import FormalProof4FHE.HasteBoots.HayateSwitchPlanFind

@[expose] public section
/-! A retained table is read from one immutable ArcSwap snapshot.
The iterator and map callbacks execute on that same snapshot. -/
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

def advance {H : Type} (m : Locals Data H) (p : ℕ) (test : Body) (cap : V) :
    Reply Data H :=
  match m.slots p with
  | .iter n f 0 => (find test n f cap).map (fun x => (x.1,m.write p (.iter n f x.2)))
  | _ => none

def cloneCall : Action
  | 277,[v] => some v
  | _,_ => none

def cloned (cap x : V) :=
  Code.evaluate (Code.plain cloneCall) Code.tableClone 2 [cap,.pair x .empty]

theorem cloned_eq (cap : V) (k : ℕ) (t : Table) :
    cloned cap (entry table k t) = some (table t) := rfl

def mapped (cap : V) : V → Option V
  | .data 0 _ => some .absent
  | .data 1 f => (cloned cap (f 0)).map Cell.present
  | _ => none

def selected : Option Table → V
  | none => .absent
  | some t => .present (table t)

theorem mapped_eq (cap : V) (d : ℕ) (u : Option Table) :
    mapped cap (cached table d u) = some (selected u) := by
  cases u <;> rfl

def searchVM : Machine Data Unit :=
  ⟨constants,fun id xs m =>
    match id,xs with
    | 245,[v] | 246,[v] | 247,[v] | 248,[v] => some (v,m)
    | 249,[.vector n f] => some (.iter n f 0,m)
    | 250,[.ptr p,cap] => advance m p Code.tableCompare cap
    | 251,[v,cap] => (mapped cap v).map (·,m)
    | _,_ => none⟩

def args (d : ℕ) (v : V) := [ok (.word d),Cell.pair v .empty]

def search (d : ℕ) (v : V) :=
  Code.evaluate searchVM Code.rootSearch 9 (args d v)

theorem search_eq (d : ℕ) (xs : List (ℕ × Table)) :
    search d (vector table xs) = some (selected (lookup xs d)) := by
  let f := entries table xs
  let input := args d (vector table xs)
  let m := Code.before searchVM Code.rootSearch 5 input ()
  let cap := m.slots 16
  let update := fun j => m.write 6 (.iter xs.length f j)
  have cmp : predicate Code.tableCompare cap d := tables_test rfl
  have step : Code.invoke searchVM Code.rootSearch 6 input () =
      Code.resume 4 10 ((find Code.tableCompare xs.length f cap).map
        (fun x => (x.1,update x.2))) := rfl
  rw [find_eq _ _ cmp] at step
  rw [search,Code.evaluate,Code.eval,Code.invoke_add _ _ 6 3,step]
  cases lookup xs d <;> rfl

end Plans
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

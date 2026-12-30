module
public import FormalProof4FHE.HasteBoots.HayateSwitchPlanExecute
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeNativeEntry
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeNativeEntryInit

@[expose] public section
/-! The four comparisons use two Iterator::find and two
Iterator::any receivers. Each callback reads its own key capture.
Arc cloning preserves the exact root and plan. -/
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

abbrev Items := List (ℕ × Table)
abbrev Frame := Entry Data State
abbrev VM := Machine Data State
abbrev Cache := Locals Data State

def initAction : Action
  | 639,[.word 2] => some (vector table [])
  | 640,[.vector 0 _] => some (.custom .store)
  | _,_ => none

def start (p : Body) (cap : V) :=
  Code.evaluate (Code.plain initAction) p 3 [cap,.absent]

def getOrInit (p : Body) (cold : Bool) (s : State) (cap : V) :=
  if cold && s.tables.isEmpty then start p cap else some (.custom .store)

theorem getOrInit_eq (p : Body) (h : p = Code.initGet ∨ p = Code.initStore)
    (cold : Bool) (s : State) (cap : V) :
    getOrInit p cold s cap = some (.custom .store) := by
  rw [getOrInit]
  split
  · rcases h with rfl | rfl <;> rfl
  · rfl

def cloneAction : Action
  | 645,[v] => some v
  | _,_ => none

def copy (p : Body) (cap : V) : V → Option V
  | .data 0 _ => some .absent
  | .data 1 f =>
    (Code.evaluate (Code.plain cloneAction) p 2 [cap,.pair (f 0) .empty]).map Cell.present
  | _ => none

theorem copy_eq (p : Body) (h : p = Code.firstClone ∨ p = Code.nextClone)
    (cap : V) (d : ℕ) (u : Option Table) :
    copy p cap (cached table d u) = some (selected u) := by
  rcases h with rfl | rfl <;> cases u <;> rfl

theorem compare_eq (p : Body)
    (which : p = Code.firstCompare ∨ p = Code.nextCompare ∨
      p = Code.initCompare ∨ p = Code.mergeCompare)
    {cap : V} {d : ℕ} (h : cap.field 0 = .word d) : predicate p cap d := by
  intro k v
  cases cap <;> try cases h
  rename_i tag fields
  change fields 0 = .word d at h
  rcases which with rfl | rfl | rfl | rfl <;>
    change flag (Cell.binary .eq (.word k) ((fields 0).deref _)) = _ <;>
    rw [h] <;> rfl

def present : V → V
  | .data 1 _ => .flag true
  | _ => .flag false

def test (p : Body) (m : Cache) (i : ℕ) (cap : V) : Reply Data State :=
  (advance m i p cap).map (fun r => (present r.1,r.2))

theorem test_eq (p : Body) (m : Cache) (i : ℕ) (cap : V) (xs : Items) (d : ℕ)
    (cmp : predicate p cap d)
    (iter : m.slots i = .iter xs.length (entries table xs) 0) :
    test p m i cap = some (.flag (lookup xs d).isSome,
      m.write i (.iter xs.length (entries table xs) (consumed d xs))) := by
  rw [test,advance,iter]
  change ((find p xs.length (entries table xs) cap).map _).map _ = _
  rw [find_eq table xs cmp]
  cases lookup xs d <;> rfl

def globals : Bank Data
  | 167 => .custom .store
  | _ => .empty

end Tables

end Plans
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

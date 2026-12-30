module
public import FormalProof4FHE.HasteBoots.HayateSwitchPlanLookup

@[expose] public section
/-! Return directly on a root hit. A retained or temporary table
provides the same root projection and the mutex-protected vector
receives exactly one additional entry. -/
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

variable (a : Access) (s : State) (d : ℕ)

def saving (x : Limb) : RootFrame :=
  ⟨34,[(1,.word d),(2,vector limb s.roots),(23,limb x)],s⟩

abbrev Answer := ConcreteNTTGoldCache.Outcome Limb

def decode (v : V) (t : State) : Option Answer :=
  match v with
  | .data 0 f =>
    match f 0 with
    | .word x => some (.success (Words.word x) t)
    | _ => none
  | .data 1 f =>
    match f 0 with
    | .data 3 _ => some .tableError
    | _ => none
  | _ => none

def observed : Progress Data State → Option Answer
  | .returned v t => decode v t
  | _ => none

def expected : Answer → Option Answer
  | .success x t => some (.success x t)
  | .tableError => some .tableError
  | _ => none

theorem root_hit (x : Limb) (b : Bank Data) :
    observed ((rootVM a).run Code.getRoot
      ((found s d (.present (entry limb d x))).start b) 16) = some (.success x s) := by
  change some (ConcreteNTTGoldCache.Outcome.success (Words.word x.val) s) = _
  rw [Words.word_val]

theorem retained_path (t : Table) : Path (rootVM a) Code.getRoot
    (snapshot s d (.present (table t))) 6 (saving s d t.root) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem saved (x : Limb) (b : Bank Data) (n : ℕ) (fit : 4 ≤ n) :
    observed ((rootVM a).run Code.getRoot ((saving s d x).start b) n) =
      some (.success x (insert s d x)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le fit
  rw [Machine.run_add]
  let m := (saving s d x).before (rootVM a) Code.getRoot b 3
  change observed ((rootVM a).run Code.getRoot (.returned (m.slots 0) m.state) k) = _
  rw [Machine.returned]
  change some (ConcreteNTTGoldCache.Outcome.success (Words.word x.val)
    (insert s d (Words.word x.val))) = _
  rw [Words.word_val]

theorem retained_hit (t : Table) (b : Bank Data) :
    observed ((rootVM a).run Code.getRoot ((snapshot s d (.present (table t))).start b) 13) =
      some (.success t.root (insert s d t.root)) := by
  obtain ⟨c,h⟩ := Entry.restart (retained_path a s d t b)
  rw [show 13 = 6+7 from rfl,Machine.run_add,h]
  exact saved a s d _ c 7 (by decide)

def generated (r : ConcreteNTTGoldTable.Outcome) : Answer :=
  match r with
  | .created t => .success t.root (insert s d t.root)
  | .tableError => .tableError
  | .assertionFailure => .assertionFailure
  | .indexFailure => .indexFailure

theorem temporary (b : Bank Data) (hd : d < 64) :
    observed ((rootVM a).run Code.getRoot ((snapshot s d .absent).start b) 13) =
      expected (generated s d (newTable d)) := by
  let vm := rootVM a
  let e := snapshot s d .absent
  let m := e.before vm Code.getRoot b 2
  have step : vm.run Code.getRoot (e.start b) 3 =
      Code.resume 38 27 ((generate d).map (·,m)) := rfl
  rw [show 13 = 3+10 from rfl,Machine.run_add,step,generate_eq hd]
  cases newTable d with
  | created t =>
    have path : (saving s d t.root).has (vm.run Code.getRoot
        (Code.resume 38 27 ((result (.created t)).map (·,m))) 6) :=
      ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
    obtain ⟨c,r⟩ := Entry.restart path
    rw [show 10 = 6+4 from rfl,Machine.run_add,r]
    exact saved a s d _ c 4 le_rfl
  | tableError => rfl
  | assertionFailure => rfl
  | indexFailure => rfl

end Plans
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

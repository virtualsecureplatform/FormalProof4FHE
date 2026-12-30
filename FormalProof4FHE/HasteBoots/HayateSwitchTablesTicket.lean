module
public import FormalProof4FHE.HasteBoots.HayateSwitchTablesPublish
public import FormalProof4FHE.HasteBoots.ConcreteNTTGoldCacheRCU

@[expose] public section
/-! Evaluate the callback on the captured vector even if its
publication ticket is stale. Compose the result with the cache model's
version test and retain intervening table publications on a root read. -/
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

open ConcreteNTTGoldCacheRCU (Attempt RootRead readRootSnapshot)
abbrev Store := ConcreteNTTGoldCacheRCU.Machine

variable (d : ℕ) (m : Store) (k : Fin m.snapshots.size)

def view : State := ⟨m.snapshots[k.val].tables,m.current.roots⟩

attribute [local irreducible] fetch proposal newTable

def commit : Option Attempt := do
  let (_,s) ← proposal (view m k) d
  if m.snapshots[k.val].version = m.version then
    some (.committed {m with version := m.version+1, current := {m.current with tables := s.tables}})
  else some (.retry s.tables)

def action : Attempt → Option Attempt
  | .committed t => some (.committed t)
  | .retry xs => some (.retry xs)
  | _ => none

theorem commit_eq (hd : d < 64) : commit d m k = action (ConcreteNTTGoldCacheRCU.attempt d m k) := by
  rw [commit,proposal_eq _ _ hd,ConcreteNTTGoldCacheRCU.attempt]
  unfold view
  cases publish d m.snapshots[k.val].tables with
  | published xs =>
    by_cases h : m.snapshots[k.val].version = m.version <;>
      simp only [published,Option.bind_eq_bind,Option.bind_some,h,ite_true,ite_false,action]
  | assertionFailure => rfl
  | indexFailure => rfl

theorem committed (hd : d < 64) (valid : ConcreteNTTGoldCacheRCU.Valid m) (t : Store)
    (h : commit d m k = some (.committed t)) :
    ConcreteNTTGoldCacheRCU.Valid t ∧ t.current.roots = m.current.roots ∧
      ∃ more, t.current.tables = m.current.tables ++ more := by
  apply ConcreteNTTGoldCacheRCU.commit_post d _ _ k valid
  rw [commit_eq _ _ _ hd] at h
  cases e : ConcreteNTTGoldCacheRCU.attempt d m k <;> rw [e] at h <;> cases h
  rfl

theorem stale (hd : d < 64) (xs : Items) (h : commit d m k = some (.retry xs)) :
    proposal (view m k) d = some (vector table xs,{view m k with tables := xs}) ∧
      m.snapshots[k.val].version ≠ m.version := by
  have run : ConcreteNTTGoldCacheRCU.attempt d m k = .retry xs := by
    rw [commit_eq _ _ _ hd] at h
    cases e : ConcreteNTTGoldCacheRCU.attempt d m k <;> rw [e] at h <;> cases h
    rfl
  obtain ⟨p,old⟩ := ConcreteNTTGoldCacheRCU.retry_origin d m k xs run
  refine ⟨?_,old⟩
  rw [proposal_eq _ _ hd,view,p]
  rfl

def read (cfg : Access) : Option RootRead :=
  match fetch cfg (view m k) d with
  | some (.success r s) =>
    some (.success r {m with current := {m.current with roots := s.roots}})
  | some .tableError => some .tableError
  | _ => none

def report : RootRead → Option RootRead
  | .success x t => some (.success x t)
  | .tableError => some .tableError
  | _ => none

theorem read_eq (hd : d < 64) (cfg : Access) :
    read d m k cfg = report (readRootSnapshot d m k) := by
  rw [read,fetch_eq _ _ _ hd,readRootSnapshot]
  unfold view
  cases getRoot d ⟨m.snapshots[k.val].tables,m.current.roots⟩ <;> rfl

end Tables

end Plans
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

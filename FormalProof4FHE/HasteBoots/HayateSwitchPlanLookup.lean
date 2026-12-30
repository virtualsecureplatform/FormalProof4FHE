module
public import FormalProof4FHE.HasteBoots.HayateSwitchPlanAccess

@[expose] public section
/-! Follow get_ntt_root from mutex acquisition to the two lookup
results. Retain the guard and the log size across both searches. -/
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

abbrev RootFrame := Entry Data State

variable (a : Access) (s : State) (d : ℕ)

def locked : RootFrame :=
  ⟨6,[(1,.word d),(2,vector limb s.roots)],s⟩

def found (v : V) : RootFrame :=
  ⟨12,[(1,.word d),(2,vector limb s.roots),(10,v)],s⟩

def snapshot (v : V) : RootFrame :=
  ⟨18,[(1,.word d),(2,vector limb s.roots),(24,v)],s⟩

theorem acquire : (locked s d).has (Code.invoke (rootVM a) Code.getRoot 3 [.word d] s) := by
  let vm := rootVM a
  let m := Code.before vm Code.getRoot 0 [.word d] s
  have first : Code.invoke vm Code.getRoot 1 [.word d] s =
      Code.resume 5 2 ((opened a s (m.slots 8)).map (·,m)) := rfl
  rw [opened_eq] at first
  rw [show 3 = 1+2 from rfl,Code.invoke_add,first]
  let e : RootFrame := ⟨2,[],s⟩
  let k := e.before vm Code.getRoot (m.write 5 (vector limb s.roots)).slots 1
  change (locked s d).has (Code.resume 2 6
    ((guarded (k.slots 9) (lock a (vector limb s.roots))).map (·,k)))
  rw [guarded_eq]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem read_roots : Path (rootVM a) Code.getRoot (locked s d) 4
    (found s d (cached limb d (lookup s.roots d))) := by
  intro b
  let m := (locked s d).before (rootVM a) Code.getRoot b 3
  let cap := m.slots 18
  let f := entries limb s.roots
  let update := fun j => m.write 12 (.iter s.roots.length f j)
  have cmp : predicate Code.rootCompare cap d := roots_test rfl
  change (found s d _).has (Code.resume 10 12
    ((find Code.rootCompare s.roots.length f cap).map (fun x => (x.1,update x.2))))
  rw [find_eq _ _ cmp]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem read_tables : Path (rootVM a) Code.getRoot (found s d .absent) 3
    (snapshot s d (selected (lookup s.tables d))) := by
  intro b
  let m := (found s d .absent).before (rootVM a) Code.getRoot b 2
  change (snapshot s d _).has (Code.resume 24 18 ((continueWith d (retained a s)).map (·,m)))
  rw [continue_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem looked : (found s d (cached limb d (lookup s.roots d))).has
    (Code.invoke (rootVM a) Code.getRoot 7 [.word d] s) := by
  obtain ⟨b,r⟩ := Entry.restart (acquire a s d)
  rw [show 7 = 3+4 from rfl,Code.invoke_add,r]
  exact read_roots a s d b

end Plans
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

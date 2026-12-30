module
public import FormalProof4FHE.HasteBoots.HayateSwitchPlanReturn

@[expose] public section
/-! Correspondence with the word-level root cache, including the
updated state. The argument bound is the width of the Rust shift. -/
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

def fetch :=
  (Code.eval (rootVM a) Code.getRoot (7+16) [.word d] s).bind (fun r => decode r.1 r.2)

theorem fetch_observed : fetch a s d =
    observed (Code.invoke (rootVM a) Code.getRoot (7+16) [.word d] s) := by
  unfold fetch Code.eval
  cases Code.invoke (rootVM a) Code.getRoot (7+16) [.word d] s <;> rfl

theorem fetch_eq (hd : d < 64) : fetch a s d = expected (getRoot d s) := by
  rw [fetch_observed]
  have pre := looked a s d
  rw [Code.invoke_add,getRoot]
  cases hr : lookup s.roots d with
  | some r =>
    rw [hr] at pre
    obtain ⟨b,h⟩ := Entry.restart pre
    rw [h]
    exact root_hit a s d r b
  | none =>
    rw [hr] at pre
    obtain ⟨b,h⟩ := Entry.restart pre
    obtain ⟨c,t⟩ := Entry.restart (read_tables a s d b)
    rw [h,cached,show 16 = 3+13 from rfl,Machine.run_add,t]
    cases ht : lookup s.tables d with
    | some u => exact retained_hit a s d u c
    | none =>
      rw [selected,temporary a s d c hd]
      cases newTable d <;> rfl

theorem success_iff (hd : d < 64) (x : Limb) (t : State) :
    fetch a s d = some (.success x t) ↔ getRoot d s = .success x t := by
  rw [fetch_eq _ _ _ hd]
  cases getRoot d s <;> simp only [expected,Option.some.injEq,reduceCtorEq]

theorem successful (hd : d < 64) (valid : ConcreteNTTGoldCache.Valid s) (x : Limb) (t : State)
    (h : fetch a s d = some (.success x t)) :
    ConcreteNTTGoldCache.Valid t ∧ ∃ u, newTable d = .created u ∧ x = u.root := by
  have post := ConcreteNTTGoldCache.getRoot_post _ _ _ valid x
    ((success_iff a s d hd x t).mp h)
  exact ⟨post.1,post.2.2.2⟩

end Plans
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

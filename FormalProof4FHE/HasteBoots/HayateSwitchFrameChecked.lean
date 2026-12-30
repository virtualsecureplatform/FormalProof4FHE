module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameScan

@[expose] public section
/-! Reaching the first transcript call is equivalent to passing
the length checks. All subsequent calls still see the original arguments. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
variable {H : Type} (vm : Machine X H) (a : Args X) (h : H) (m : Locals X H) (t : H)

theorem s12 : (m12 vm a h).state = h := rfl
theorem s20 : (after vm 12 (restore a m) 3).state = m.state := rfl
theorem s26 : (after vm 20 (restore a m) 3).state = m.state := rfl
theorem s32 : (after vm 26 (restore a m) 3).state = m.state := rfl
theorem s36 : (after vm 32 (restore a m) 2).state = m.state := rfl

def base :=
  let b := m12 vm a h
  let c := after vm 12 (restore a b) 3
  let d := after vm 20 (restore a c) 3
  let e := after vm 26 (restore a d) 3
  after vm 32 (restore a e) 2

theorem base_state : (base vm a h).state = h := by
  unfold base
  simp only [s36,s32,s26,s20,s12]

theorem entry_eq : entry vm a h = restore a (base vm a h) := rfl

def beginScan := after vm 36 (restore a (base vm a h)) 6

def atTape := walk vm a 0 a.limit (beginScan vm a h)

theorem ready : (atTape vm a h).state = h ∧ Fixed a (atTape vm a h) := by
  have savedAll := walk_fixed vm a (beginScan vm a h) 0 a.limit
  have eq := (enumerate vm a (base vm a h) h).1
  exact ⟨savedAll.1.trans (eq.trans (base_state vm a h)),savedAll.2⟩

def Args.checked (a : Args X) :=
  a.targets.len = (a.stage 0).rows ∧ a.weights.len = (a.stage 0).width ∧
  a.size = a.links+1 ∧ a.roots.len = (a.links+1+2^64-1) % 2^64 ∧
  a.last.len = (a.stage a.links).width ∧ ∀ i, i < a.links+1 → a.good i

theorem checked_iff (nz : a.nonzero) :
    accepts vm 0 (a.init h) t ↔ a.checked ∧ accepts vm 50 (atTape vm a h) t := by
  have stream : accepts vm 36 (entry vm a h) t ↔
      (∀ i, 0 ≤ i → i < a.limit → a.good i) ∧ accepts vm 50 (atTape vm a h) t := by
    rw [entry_eq]
    exact (enumerate vm a (base vm a h) t).2.trans
      (scan vm a (beginScan vm a h) t nz 0 a.limit (Nat.zero_add _))
  rw [← show start a h = a.init h from rfl, initial,stream,Args.checked]
  by_cases size : a.size = a.links+1
  · have lim : a.limit = a.links+1 := by rw [Args.limit,size,Nat.min_self]
    simp only [lim,Nat.zero_le,forall_const,and_assoc]
  simp only [size, false_and, and_false]

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

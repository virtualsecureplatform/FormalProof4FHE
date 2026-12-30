module
public import FormalProof4FHE.HasteBoots.HayateSwitchDotJoin
public import FormalProof4FHE.HasteBoots.HayateSwitchWideMac

@[expose] public section
/-! Scalar dot_ext over arbitrary pairs of raw slices. The execution
uses the shorter length and the actual 2²⁰-product reduction boundary.
The step count witnesses termination in the frame model. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

namespace Dot
open Source.Code (Entry Path Total)

def machine : Machine Unit Unit :=
  ⟨globals,service initial accumulate (fun s => (finalize s).map unpackRow) sumRows⟩

theorem machine_eq : machine = vm := by
  rw [machine,initial_run,funext (fun s => funext (fun a => funext (accumulate_run s a))),
    funext finalize_run]
  rfl

namespace Task
variable (t : Task)

def steps (n : ℕ) := 18*n+2

def scalar (a b : V) (n : ℕ) :=
  Code.evaluate machine body (5+steps n) [a,b]

theorem zero_value : value (unpackRow initialRow) = 0 := by
  apply HayateGoldSix.basis.equivFun.injective
  rw [value,LinearEquiv.apply_symm_apply,map_zero]
  funext i
  fin_cases i <;> rfl

theorem correct_value {i : ℕ} {x : V} (h : t.Correct i x) :
    value (unpackRow x) = t.upto i := by
  rcases h with ⟨rfl,rfl⟩ | ⟨y,rfl,h⟩
  · simp [zero_value,upto]
  · rw [read_row,h]

theorem exit (x : V) (h : t.Correct t.limit x) :
    Total vm body (t.outer t.limit x) (steps 0)
      (fun v _ => value (unpackRow v) = t.upto t.limit) := by
  apply Code.Total.returned _ (s := ()) (t.correct_value h)
  intro b
  let e := t.outer t.limit x
  let m := e.before vm body b 0
  have first : vm.run body (e.start b) 1 =
      .atBlock (if decide (t.limit < t.limit) then 10 else 11) m := rfl
  rw [decide_eq_false (lt_irrefl t.limit)] at first
  rw [show steps 0 = 1+1 from rfl,Machine.run_add,first]
  rfl

attribute [local irreducible] Machine.run

theorem all (start : ℕ) (x : V) (h : t.Correct start x) (le : start ≤ t.limit)
    (fit : t.limit ≤ 2^63) :
    Total vm body (t.outer start x) (steps (t.limit-start))
      (fun v _ => value (unpackRow v) = t.upto t.limit) := by
  rcases le.eq_or_lt with rfl | lt
  · rw [Nat.sub_self]
    exact t.exit x h
  · obtain ⟨y,c,ok,cost,run⟩ := t.tile start x lt fit h
    have inc : start < t.next start ∧ t.next start ≤ t.limit := by unfold next; omega
    exact (all (t.next start) y ok inc.2 fit).after run (by unfold steps; omega)
termination_by t.limit-start
decreasing_by omega

theorem scalar_run (fit : t.limit ≤ 2^63) :
    ∃ v, scalar (list t.n t.a) (list t.m t.b) t.limit = some v ∧
      value (unpackRow v) = t.upto t.limit := by
  obtain ⟨v,s,r,h⟩ := (t.all 0 initialRow t.init (Nat.zero_le _) fit).use t.enter
  refine ⟨v,?_,h⟩
  rw [Nat.sub_zero,args] at r
  rw [scalar,machine_eq,Code.evaluate,Code.eval,Code.invoke_add,r]
  rfl

end Task

end Dot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

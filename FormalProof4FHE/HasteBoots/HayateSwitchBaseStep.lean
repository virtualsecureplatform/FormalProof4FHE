module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseFourth

@[expose] public section
/-! Joining both branches of dot_step_160. The short path updates
only the even chain. The wide path processes four successive rows. -/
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

namespace BaseDot
open Source.Code (Entry Path Total)

namespace Task
variable (t : Task) (i : ℕ) (d : Fin 6) (s : Chains)

def wide := decide (i+4 ≤ t.len)
def stride := if t.wide i then 4 else 1

def advance : Chains :=
  if t.wide i then
    (t.first (i+2) d (t.first i d s.1),t.first (i+3) d (t.first (i+1) d s.2))
  else (t.first i d s.1,s.2)

theorem stay (h : t.wide i = false) :
    Total stepVM stepBody (t.added i d false s) 2
      (fun v _ => v = pack (t.advance i d s)) := by
  rw [advance,h]
  intro b
  let m := (t.added i d false s).before stepVM stepBody b 1
  refine ⟨m.slots 0,(),rfl,?_⟩
  change Cell.data 0 _ = Cell.data 0 _
  congr 1
  funext j
  rcases j with _|⟨_|j⟩ <;> rfl

theorem moved (h : t.wide i = true) :
    Total stepVM stepBody (t.fourth i d s) 1
      (fun v _ => v = pack (t.advance i d s)) := by
  rw [advance,h]
  intro b
  let m := (t.fourth i d s).before stepVM stepBody b 0
  refine ⟨m.slots 0,(),rfl,?_⟩
  change Cell.data 0 _ = Cell.data 0 _
  congr 1
  funext j
  rcases j with _|⟨_|j⟩ <;> rfl

attribute [local irreducible] Machine.run

theorem step_total (lt : i < t.len) (fit : t.len < 2^30) :
    Total stepVM stepBody (t.start i d (t.wide i) s) 19
      (fun v _ => v = pack (t.advance i d s)) := by
  cases h : t.wide i with
  | false => exact (t.stay i d s h).after (t.common i d false s lt) (by decide)
  | true =>
    have enough : i+4 ≤ t.len := of_decide_eq_true h
    have run := ((((t.common i d true s lt).trans (t.choose_wide i d s)).trans
      (t.second_run i d s (by omega) fit)).trans (t.third_run i d s (by omega) fit)).trans
      (t.fourth_run i d s (by omega) fit)
    exact (t.moved i d s h).after run (by decide)

theorem step_run (lt : i < t.len) (fit : t.len < 2^30) :
    step (t.args i d (t.wide i) s) = some (pack (t.advance i d s)) := by
  obtain ⟨_,_,run,rfl⟩ := (t.step_total i d s lt fit).use (t.enter i d (t.wide i) s)
  rw [step,Code.evaluate,Code.eval,Code.invoke_add,run]
  rfl

theorem progress (lt : i < t.len) : i < i+t.stride i ∧ i+t.stride i ≤ t.len := by
  unfold stride wide
  simp only [decide_eq_true_eq]
  split <;> omega

end Task

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

module
public import FormalProof4FHE.HasteBoots.HayateAverage

@[expose] public section
/-!
# Weight of a sparse event on a superposition of addresses

The test may depend on the entire joint basis, including the
compressed database. Its exceptional fraction must be bounded
at each fixed basis element. No database is observed here.
-/
namespace FormalProof4FHE.HasteBoots.HayateSelection

open HayateAverage (mean rms)
open HayateWave (Wave amp mass cut)
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

variable {D Y I : Type} [Fintype D] [Fintype Y] [Fintype I] {ε : ℝ}

def rare (p : Y → I → Prop) (ε : ℝ) :=
  ∀ i, ((univ.filter (fun y => p y i)).card : ℝ) / Fintype.card Y ≤ ε

theorem point (p : Y → I → Prop) (small : rare p ε) (v : Wave I) :
    (mean fun y => mass (cut (p y) v)) ≤ ε * mass v := by
  simp_rw [HayateWave.weight]
  rw [← HayateAverage.sum_mean (fun i y => if p y i then ‖v i‖^2 else 0),mass,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mean,← sum_filter,sum_const,nsmul_eq_mul,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (small i) (sq_nonneg _)

def port (s : I → D) (v : Wave I) (x : D) := cut (fun i => s i = x) v
def part (s : I → D) (p : D → Y → I → Prop) (v : Wave I) (x : D) (y : Y) :=
  amp (cut (p x y) (port s v x))

theorem marked (s : I → D) (p : D → Y → I → Prop) (v : Wave I)
    (small : ∀ x, rare (p x) ε) (hε : 0 ≤ ε) (hv : amp v ≤ 1) :
    rms (part s p v) ≤ √ε := by
  apply HayateAverage.from_sq
  simp only [part,HayateWave.square]
  refine (sum_le_sum (fun x _ => point _ (small x) (port s v x))).trans ?_
  unfold port
  rw [← mul_sum,HayateWave.choose]
  have h := pow_le_pow_left₀ (HayateWave.pos v) hv 2
  rw [HayateWave.square,one_pow] at h
  exact mul_le_of_le_one_right hε h

theorem total [Nonempty Y] (s : I → D) (v : Wave I) :
    rms (fun x (_ : Y) => amp (port s v x)) = amp v := by
  simp only [rms,HayateWave.square,HayateAverage.const,port,HayateWave.choose]
  rfl

theorem exchange [DecidableEq D] (x : D) (v : (D → Y) → ℝ) [Nonempty Y] :
    (mean fun f => mean fun y => v (Function.update f x y)) = mean v := by
  let swap := fun a : (D → Y) × Y => (Function.update a.1 x a.2,a.1 x)
  have inv : Function.Involutive swap := by rintro ⟨f,y⟩; simp [swap]
  have h := HayateAverage.permutation inv.toPerm (fun a => v a.1)
  change (mean fun f => mean fun y => v (Function.update f x y)) =
    mean fun f => mean fun _ : Y => v f at h
  simp only [HayateAverage.const] at h
  exact h

end
end FormalProof4FHE.HasteBoots.HayateSelection

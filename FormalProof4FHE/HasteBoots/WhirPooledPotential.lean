module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkSeed

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledPotential

/- A potential on the remaining collision-free executions. Homogenizing
with x+y=1 reduces all three polynomial checks to nonnegative coefficients. -/
noncomputable section

def span : ℝ := 2^128 + 2^48

def poly (x s : ℝ) :=
  (846593*x*s^7 - 1000000*x^2*s^6 + 564395*x^3*s^5 - 506498*x^4*s^4 +
    256947*x^5*s^3 - 233809*x^6*s^2 + 128051*x^7*s - 55679*x^8) / 1000000

def credit (i : ℕ) := poly (i / span) 1

theorem range (i : ℕ) (hi : i ≤ 2^128 + 2^48) :
    0 ≤ credit i ∧ credit i ≤ 1 := by
  have check (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      0 ≤ poly x (x+y) ∧ poly x (x+y) ≤ (x+y)^8 := by
    constructor
    · unfold poly; ring_nf; positivity
    · rw [← sub_nonneg]; unfold poly; ring_nf; positivity
  have top : (i : ℝ) ≤ span := by unfold span; exact_mod_cast hi
  have pos : 0 < span := by unfold span; positivity
  have h := check (i/span) (1-i/span) (by positivity)
    (sub_nonneg.mpr ((div_le_one pos).mpr top))
  rw [add_sub_cancel,one_pow] at h
  exact h

set_option maxHeartbeats 4000000 in
private theorem polynomial (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let s := x+y
    let p := poly (x + s / span) s
    0 ≤ s * (poly x s + s^8 * (847/1000 / 2^128) - p) -
      (s^8-p) * ((2 * x * span + s) / 2^256) := by
  dsimp only
  unfold poly span
  ring_nf
  positivity

theorem step (i : ℕ) (hi : i ≤ 2^128 + 2^48) :
    credit (i+1) + (1-credit (i+1)) * ((2*(i:ℝ)+1)/2^256) ≤
      credit i + 847/1000 / 2^128 := by
  have top : (i : ℝ) ≤ span := by unfold span; exact_mod_cast hi
  have pos : 0 < span := by unfold span; positivity
  have h := polynomial (i/span) (1-i/span) (by positivity)
    (sub_nonneg.mpr ((div_le_one pos).mpr top))
  dsimp only at h
  rw [add_sub_cancel,one_pow,one_mul,← add_div,mul_assoc 2,div_mul_cancel₀ _ pos.ne'] at h
  unfold credit
  push_cast
  linarith only [h]

end
end FormalProof4FHE.HasteBoots.WhirPooledPotential

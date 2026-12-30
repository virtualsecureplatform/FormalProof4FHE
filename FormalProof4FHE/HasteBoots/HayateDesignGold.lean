module
public import FormalProof4FHE.HasteBoots.HayateDesignMoment
public import FormalProof4FHE.HasteBoots.HayateProjectionProfile

@[expose] public section
/-! Integer budgets for the random design, including the translated list cost. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module
open scoped Classical
noncomputable section



open WhirParameters HayateOrbit.Profile

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16400

def degree (b : Bool) (r : ℕ) := r * (k b - r)
def bits (b : Bool) (r : ℕ) := if r = 1 then n b else 9 * n b

theorem arithmetic (b : Bool) :
    ∀ i : Fin 8, let r := i.val+1
    let d := degree b r
    r^256 ≤ 2^logUpper r ∧ (r+1)^256 ≤ 2^logUpper (r+1) ∧
    r*9+d ≤ r*threshold b ∧
    (bits b r + 272)*256 + logUpper r*d + logUpper (r+1)*n b ≤
      16320*(r*threshold b - (r*9+d)) := by
  cases b <;> decide +kernel

theorem scale {r d N a t : ℕ} (hr : r^256 ≤ 2^logUpper r)
    (hs : (r+1)^256 ≤ 2^logUpper (r+1))
    (bound : a*256 + logUpper r*d + logUpper (r+1)*N ≤ 16320*t) :
    2^a * r^d * (r+1)^N ≤ goldilocksPrime^t := by
  have gold : 2^16320 ≤ goldilocksPrime^256 := by
    have h := Nat.pow_le_pow_left (show 2^255 ≤ goldilocksPrime^4 by decide +kernel) 64
    rw [← pow_mul,← pow_mul] at h
    exact h
  apply (Nat.pow_le_pow_iff_left (by decide : 256 ≠ 0)).mp
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    mul_comm d,mul_comm N,mul_comm t,pow_mul r,pow_mul (r+1),pow_mul goldilocksPrime]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr d))
    (Nat.pow_le_pow_left hs N)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  refine (Nat.pow_le_pow_right (by decide) bound).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left gold _

def cap (b : Bool) (r : ℕ) :=
  2 * r^degree b r * goldilocksPrime^degree b r

theorem budget (b : Bool) {r : ℕ} (hr : r ∈ Icc 1 8) :
    cost goldilocksPrime (n b) 8 r * ((r+1)^n b * cap b r) * (8 * 2^268) ≤
      goldilocksPrime ^ (r*threshold b) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hr
  have cert := arithmetic b ⟨r-1,by omega⟩
  simp only [Nat.sub_add_cancel hl] at cert
  obtain ⟨u,v,le,bound⟩ := cert
  have c : cost goldilocksPrime (n b) 8 r ≤ goldilocksPrime^(r*9) * 2^bits b r := by
    unfold cost bits
    split
    · exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    · rw [← pow_mul,← pow_mul]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c)).trans ?_
  calc
    _ = (2^(bits b r + 272) * r^degree b r * (r+1)^n b) *
        goldilocksPrime^(r*9+degree b r) := by
      unfold cap
      rw [pow_add,pow_add,show (2:ℕ)^272 = 2*(8*2^268) by decide +kernel]
      ac_rfl
    _ ≤ _ := by
      refine (Nat.mul_le_mul_right _ (scale u v bound)).trans ?_
      rw [← pow_add,Nat.sub_add_cancel le]

variable {F V J I : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype V] [Fintype J] [Fintype I]

/-- Uniform and independent base-field weights. Only the deterministic
subspace count remains a hypothesis, separately for each rank. -/
theorem gold_design (b : Bool) (p : I → V →ₗ[F] F) (L : I → V →ₗ[F] (J → F))
    (field : Fintype.card F = goldilocksPrime) (length : Fintype.card I = n b)
    (count : ∀ r ∈ Icc 1 8, incidence p L r (cap b r)) :
    ∃ bad : Finset (I → J → F), bad.card * 2^268 ≤ Fintype.card (I → J → F) ∧
      ∀ a ∉ bad, (∀ y, design F (agreeing (encode p L a) y) (threshold b) 8) ∧
        HayateOrbit.lists univ (encode p L a) (agreement b) 8 := by
  apply randomized p L (by decide)
  · rw [length]
    cases b <;> decide +kernel
  intro r hr
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (group_loss p L (count r hr)))).trans ?_
  rw [field,length]
  exact budget b hr

end
end FormalProof4FHE.HasteBoots.HayateDesign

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

/-- Length, inverse rate, window width, design threshold, agreement,
query draws, out-of-domain samples and fold budget, in protocol order. -/
structure Stage where
  K : ℕ
  rate : ℕ
  w : ℕ
  t : ℕ
  A : ℕ
  draws : ℕ
  samples : ℕ
  folds : ℕ

def stage : Fin 6 → Stage
  | 0 => ⟨2048,4,8,2777,3379,210,4,1⟩
  | 1 => ⟨256,8,9,458,617,155,6,3⟩
  | 2 => ⟨262144,4,8,354410,431540,210,6,3⟩
  | 3 => ⟨16384,8,8,27665,39155,154,7,4⟩
  | 4 => ⟨1024,16,9,2556,3939,131,7,4⟩
  | 5 => ⟨128,32,9,516,874,121,6,3⟩

def Stage.N (s : Stage) := s.K * s.rate

def degree (s : Stage) (r : ℕ) := r * (s.K - r)
def bits (s : Stage) (r : ℕ) := if r = 1 then s.N else (s.w+1) * s.N
def upper (r : ℕ) := if r = 10 then 851 else logUpper r

theorem arithmetic : ∀ j : Fin 6, let s := stage j
    ∀ i : Fin s.w, let r := i.val+1
    let d := degree s r
    r^256 ≤ 2^upper r ∧ (r+1)^256 ≤ 2^upper (r+1) ∧
    r*(s.w+1)+d ≤ r*s.t ∧
    (bits s r + 273)*256 + upper r*d + upper (r+1)*s.N ≤
      16320*(r*s.t - (r*(s.w+1)+d)) := by decide +kernel

theorem params : ∀ j : Fin 6, let s := stage j
    0 < s.K ∧ s.K ≤ s.N ∧ 0 < s.w ∧ s.w ≤ 16 ∧
    s.N + s.w*s.t ≤ (s.w+1)*s.A ∧
    (s.A-1)^s.draws * 2^268 ≤ s.N^s.draws := by decide +kernel

theorem scale {r d N a t : ℕ} (hr : r^256 ≤ 2^upper r)
    (hs : (r+1)^256 ≤ 2^upper (r+1))
    (bound : a*256 + upper r*d + upper (r+1)*N ≤ 16320*t) :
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

def cap (s : Stage) (r : ℕ) :=
  2 * r^degree s r * goldilocksPrime^degree s r

theorem budget (j : Fin 6) {r : ℕ} (hr : r ∈ Icc 1 (stage j).w) :
    let s := stage j
    cost goldilocksPrime s.N s.w r * ((r+1)^s.N * cap s r) * (s.w * 2^268) ≤
      goldilocksPrime ^ (r*s.t) := by
  let s := stage j
  obtain ⟨hl,hu⟩ := mem_Icc.mp hr
  have cert := arithmetic j ⟨r-1,by omega⟩
  simp only [Nat.sub_add_cancel hl] at cert
  obtain ⟨u,v,le,bound⟩ := cert
  have c : cost goldilocksPrime s.N s.w r ≤
      goldilocksPrime^(r*(s.w+1)) * 2^bits s r := by
    unfold cost bits
    split
    · exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    · rw [← pow_mul,← pow_mul]
  have few : s.w ≤ 16 := (params j).2.2.2.1
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ c)
    (Nat.mul_le_mul_right _ few)).trans ?_
  calc
    _ = (2^(bits s r + 273) * r^degree s r * (r+1)^s.N) *
        goldilocksPrime^(r*(s.w+1)+degree s r) := by
      unfold cap
      rw [pow_add,pow_add,show (2:ℕ)^273 = 2*(16*2^268) by decide +kernel]
      ac_rfl
    _ ≤ _ := by
      refine (Nat.mul_le_mul_right _ (scale u v bound)).trans ?_
      rw [← pow_add,Nat.sub_add_cancel le]

variable {F V J I : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype V] [Fintype J] [Fintype I]

theorem gold_design (j : Fin 6) (p : I → V →ₗ[F] F) (L : I → V →ₗ[F] (J → F))
    (field : Fintype.card F = goldilocksPrime) (length : Fintype.card I = (stage j).N)
    (count : ∀ r ∈ Icc 1 (stage j).w, incidence p L r (cap (stage j) r)) :
    let s := stage j
    ∃ bad : Finset (I → J → F), bad.card * 2^268 ≤ Fintype.card (I → J → F) ∧
      ∀ a ∉ bad, (∀ y, design F (agreeing (encode p L a) y) s.t s.w) ∧
        HayateOrbit.lists univ (encode p L a) s.A s.w := by
  apply randomized p L (params j).2.2.1
  · rw [length]
    exact (params j).2.2.2.2.1
  intro r hr
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (group_loss p L (count r hr)))).trans ?_
  rw [field,length]
  exact budget j hr

end
end FormalProof4FHE.HasteBoots.HayateDesign

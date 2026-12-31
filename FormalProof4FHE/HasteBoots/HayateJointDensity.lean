module
public import FormalProof4FHE.HasteBoots.HayateJointLine

@[expose] public section
/-! Double counting over all translates of an axis. The bad lines can depend on
the sample tape. They are charged by their density, without requiring a
union bound over all partial coefficient vectors. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {E : Type} [Field E] [Fintype E] {n : ℕ}

def size {X : Type} [Fintype X] (P : X → Prop) := (univ.filter P).card

theorem size_univ {X : Type} [Fintype X] (P : X → Prop) : size P ≤ Fintype.card X :=
  card_le_univ _

theorem size_mono {X : Type} [Fintype X] {P Q : X → Prop} (h : ∀ x, P x → Q x) :
    size P ≤ size Q := card_le_card fun x hx =>
  mem_filter.mpr ⟨mem_univ _,h x (mem_filter.mp hx).2⟩

theorem size_sum {X : Type} [Fintype X] (P : X → Prop) :
    size P = ∑ x, if P x then 1 else 0 := by rw [size,card_filter]

theorem translated_size (i : Fin n) (P : Scales n E → Prop) :
    (∑ b : Scales n E, size fun x : E => P (b + axis i x)) =
      size P * Fintype.card E := by
  simp only [size_sum]
  rw [sum_comm]
  have eq (x : E) :
      (∑ b, if P (b + axis i x) then 1 else 0) =
        ∑ b, if P b then 1 else 0 :=
    Equiv.sum_comp (Equiv.addRight (axis i x)) (fun b => if P b then 1 else 0)
  simp_rw [eq]
  rw [sum_const,card_univ,smul_eq_mul,mul_comm]

local notation "q" => Fintype.card E
local notation "N" => Fintype.card (Scales n E)

theorem count_axis (i : Fin n) (P Q B : Scales n E → Prop) (T : ℕ)
    (few : ∀ b, ¬ B b → ¬ Q b → size (fun x : E => P (b + axis i x)) ≤ T) :
    size P * q ≤ size Q * q + (N * T + size B * q) := by
  have each (b : Scales n E) :
      size (fun x : E => P (b + axis i x)) ≤
        (if Q b then 1 else 0) * q + (T + (if B b then 1 else 0) * q) := by
    have le := size_univ (fun x : E => P (b + axis i x))
    by_cases h : Q b
    · rw [ite_eq_left h,one_mul]; omega
    by_cases g : B b
    · rw [ite_eq_left g,one_mul]; omega
    simpa only [ite_eq_right h,ite_eq_right g,zero_mul,add_zero,zero_add] using few b g h
  rw [← translated_size i]
  refine (sum_le_sum fun b _ => each b).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,sum_const,card_univ,smul_eq_mul,
    size_sum,size_sum]

theorem telescope (f : ℕ → ℕ) (charge : Fin n → ℕ)
    (h : ∀ i : Fin n, f i ≤ f (i.val+1) + charge i) :
    f 0 ≤ f n + ∑ i, charge i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have first := ih (fun i => charge i.castSucc) (fun i => h i.castSucc)
    have last := h (Fin.last n)
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last] at last
    omega

theorem count_all (P : ℕ → Scales n E → Prop) (B : Fin n → Scales n E → Prop)
    (T : ℕ) (few : ∀ (i : Fin n) b, ¬ B i b → ¬ P (i.val+1) b →
      size (fun x : E => P i.val (b + axis i x)) ≤ T)
    (no : ∀ b, ¬ P n b) :
    size (P 0) * q ≤ n * (N * T) + (∑ i, size (B i)) * q := by
  have bound := telescope (fun k => size (P k) * q) (fun i => N * T + size (B i) * q)
    (fun i => count_axis i _ _ _ T (few i))
  have empty : size (P n) = 0 := by simp [size,no]
  simpa only [empty,zero_mul,zero_add,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,← sum_mul] using bound

def heavy {Z : Type} (B : Fin n → Scales n E → Z → Prop) (D : ℕ) (z : Z) :=
  N < (∑ i, size (fun b => B i b z)) * (2*D)

theorem heavy_size {Z : Type} [Fintype Z] (B : Fin n → Scales n E → Z → Prop) (D : ℕ)
    (small : ∀ i b, size (B i b) * (2*D) * (2*D) * n ≤ Fintype.card Z) :
    size (heavy B D) * (2*D) ≤ Fintype.card Z := by
  by_cases hn : n = 0
  · subst n
    simp [size_sum,heavy]
  let cost := fun z => ∑ i, size (fun b => B i b z)
  have upper : (∑ z, cost z) * (2*D) * (2*D) ≤ N * Fintype.card Z := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hn)
    have count : (∑ z, cost z) = ∑ i, ∑ b, size (B i b) := by
      unfold cost
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [size_sum]
      rw [sum_comm]
    rw [count,sum_mul,sum_mul,sum_mul]
    have one (i : Fin n) : (∑ b, size (B i b)) * (2*D) * (2*D) * n ≤
        N * Fintype.card Z := by
      rw [sum_mul,sum_mul,sum_mul]
      simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum
        (s := univ) (fun b _ => small i b)
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm n] using
      sum_le_sum (s := univ) (fun i _ => one i)
  have lower : size (heavy B D) * N ≤ (∑ z, cost z) * (2*D) := by
    rw [size,← smul_eq_mul,← sum_const,sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset (filter_subset (heavy B D) univ))
    exact sum_le_sum fun z hz => Nat.le_of_lt (mem_filter.mp hz).2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < N from Fintype.card_pos)
  rw [← mul_assoc,mul_comm N]
  exact (Nat.mul_le_mul_right _ lower).trans upper

theorem few_mixes {Z : Type} (B : Fin n → Scales n E → Z → Prop)
    (T D : ℕ) (room : n * T * (2*D) ≤ q) {z : Z} (light : ¬ heavy B D z)
    (P : ℕ → Scales n E → Prop)
    (few : ∀ (i : Fin n) b, ¬ B i b z → ¬ P (i.val+1) b →
      size (fun x : E => P i.val (b + axis i x)) ≤ T)
    (no : ∀ b, ¬ P n b) :
    size (P 0) * D ≤ N := by
  have le := count_all P (fun i b => B i b z) T few no
  have lo := Nat.mul_le_mul_left N room
  have hi := Nat.mul_le_mul_right q (Nat.le_of_not_gt light)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q from Fintype.card_pos)
  have aux : size (P 0) * q * (2*D) ≤ N * q + N * q := by
    refine (Nat.mul_le_mul_right (2*D) le).trans ?_
    exact (le_of_eq (by ring : (n * (N*T) + (∑ i, size (fun b => B i b z)) * q) * (2*D) =
      N * (n*T*(2*D)) + (∑ i, size (fun b => B i b z)) * (2*D) * q)).trans
      (Nat.add_le_add lo hi)
  rw [show size (P 0) * q * (2*D) = 2 * (size (P 0) * D * q) by ring] at aux
  omega

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

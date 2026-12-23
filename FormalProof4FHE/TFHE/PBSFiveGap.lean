module
public import FormalProof4FHE.TFHE.PBSFiveDigit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant

theorem combo_mod (q : Choice) {a b c d A B C D : ℤ}
    (h₁ : a ≡ A [ZMOD 2^32]) (h₂ : b ≡ B [ZMOD 2^32])
    (h₃ : c ≡ C [ZMOD 2^32]) (h₄ : d ≡ D [ZMOD 2^32]) :
    combo q a b c d ≡ combo q A B C D [ZMOD 2^32] :=
  (h₄.mul_left _).sub (((h₁.mul_left _).add (h₂.mul_left _)).add (h₃.mul_left _))

theorem combo_small (q : Choice) {a b c d n : ℤ}
    (h₁ : small n a) (h₂ : small n b) (h₃ : small n c) (h₄ : small n d) :
    small (12*n) (combo q a b c d) := by
  obtain ⟨e,he,ha⟩ := h₁
  obtain ⟨f,hf,hb⟩ := h₂
  obtain ⟨g,hg,hc⟩ := h₃
  obtain ⟨u,hu,hd⟩ := h₄
  exact ⟨_,combo_bound q he hf hg hu,combo_mod q ha hb hc hd⟩

theorem residual (x : ℤ) : small 131072 (x - expandedWord x 2 7) := by
  obtain ⟨k,hk⟩ := decomposition x 2 7 18
  change x - expandedWord x 2 7 = roundingError x 18 + 2^32*k at hk
  refine ⟨roundingError x 18,?_,(Int.modEq_iff_add_fac.mpr ⟨k,hk⟩).symm⟩
  rw [abs_le]
  norm_num [roundingError,halfStep]
  omega

def mix (q : Choice) (a b c d : Poly) : Poly := fun i => combo q (a i) (b i) (c i) (d i)
def nearZero (n : ℤ) (a : Poly) := ∀ i : Place, small n (2*a (Double.index i))

theorem extracted (q : Choice) (x y z w : Stored)
    (h : oddRelation q (doubled x) (doubled y) (doubled z) (doubled w)) :
    nearZero 1572864 (mix q (x false) (y false) (z false) (w false)) := by
  intro i
  let t := rearSlot i
  have hh (a : Stored) : small 131072
      ((a false (Double.index i))*2 - expandedWord (word t (doubled a)) 2 7) := by
    apply (residual (word t (doubled a))).of_eq _ le_rfl
    rw [mul_comm]
    exact (rear_value a i).symm.sub_right _
  have ht := combo_small q (hh x) (hh y) (hh z) (hh w)
  have he := expansion q _ _ _ _ h t
  apply ht.of_eq _ (by norm_num)
  apply congrArg (fun a : ℤ => a % 2^32)
  rw [mix,mul_comm,← combo_mul]
  unfold combo at he ⊢
  linear_combination he

theorem unique_bound {α : Type} [Fintype α] [Nonempty α] (p : α → Prop)
    (h : ∀ x y, p x → p y → x = y) :
    (𝔼 x, flag (p x)) ≤ 1 / (Fintype.card α:ℝ) := by
  classical
  have hs : (∑ x, flag (p x)) ≤ 1 := by
    by_cases hp : ∃ x, p x
    · obtain ⟨x,hx⟩ := hp
      rw [Finset.sum_eq_single x,flag_true hx]
      · intro y _ hy
        exact flag_false fun hpy => hy (h y x hpy hx)
      · simp
    · simp [flag_false (not_exists.mp hp _)]
  rw [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right hs (by positivity)

def points (u : Place → Fin 2) : Poly :=
  fun j => 1048576 * (u ⟨(j.val-1)%300,by omega⟩).val

theorem points_at (u : Place → Fin 2) (i : Place) :
    points u (Double.index i) = 1048576 * (u i).val := by
  have h : (⟨((Double.index i).val-1)%300,by omega⟩ : Place) = i := by
    apply Fin.ext
    simp [Double.index,Nat.mod_eq_of_lt i.isLt]
  rw [points,h]

theorem grid_bound {α : Type} [Fintype α] [Nonempty α] {f : α → Poly}
    (h : Spreads f 512 204) :
    (𝔼 x, flag (nearZero 2000000 (f x))) ≤ 1/2^300 := by
  obtain ⟨g,hg⟩ := h
  choose e he using fun u => hg (points u)
  apply perm_bound _ e
  intro x
  refine (unique_bound _ ?_).trans ?_
  · intro u v hu hv
    funext i
    apply Fin.ext
    obtain ⟨d,hd,h₁⟩ := he u x (Double.index i)
    obtain ⟨w,hw,h₂⟩ := he v x (Double.index i)
    obtain ⟨a,ha,h₃⟩ := hu i
    obtain ⟨b,hb,h₄⟩ := hv i
    rw [points_at] at h₁ h₂
    rw [abs_le] at hd hw ha hb
    unfold Int.ModEq at *
    omega
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  rw [Nat.cast_pow,Nat.cast_ofNat]

end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

module
public import FormalProof4FHE.TFHE.PBSFiberExact
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 256

namespace Circuit.Fiber
open Double Triple.Dormant

abbrev Test := Fin 16777216
abbrev Pieces := Shape × Fin 2049

def part (x : ℤ) (a : Pieces) (j : Test) :=
  ∃ e : ℤ, x + 256*j.val - center a.1 ≡ e [ZMOD 2^32] ∧ (e+262212)/256 = a.2.val

theorem part_unique (x : ℤ) (a : Pieces) (j k : Test) (hj : part x a j) (hk : part x a k) :
    j = k := by
  obtain ⟨u,hu,he⟩ := hj
  obtain ⟨v,hv,hf⟩ := hk
  have ht := hu.sub hv
  rw [show x + (256:ℤ)*j.val - center a.1 - (x + 256*k.val - center a.1) =
    256 * ((j.val:ℤ)-k.val) by ring] at ht
  norm_num [Int.ModEq] at ht
  apply Fin.ext
  omega

theorem at_most (x : ℤ) :
    (𝔼 j : Test, flag (closeTo 262212 (x+256*j.val))) ≤ 2987442/16777216 := by
  refine le_trans ?_ ((Four.sum_bound (part x) (fun a => Five.unique_bound _ (part_unique x a))).trans ?_)
  · apply Finset.expect_le_expect
    intro j _
    apply monoFlag
    rintro ⟨q,e,he,hu⟩
    rw [abs_le] at he
    let b : Fin 2049 := ⟨((e+262212)/256).toNat,by omega⟩
    exact ⟨(q,b),e,hu,by simp only [b];omega⟩
  norm_num [Pieces,Test,Shape,Fintype.card_prod,Fintype.card_fun]

def units (reuse : Bool) : ℤ := if reuse then 1 else 2

def grid (reuse : Bool) (y : Suffix → Test) : Poly := fun j =>
  units reuse * (y ⟨(j.val-1)%394,by change _ < 394;omega⟩).val

theorem grid_at (reuse : Bool) (y : Suffix → Test) (i : Suffix) :
    grid reuse y (ix i) = units reuse * (y i).val := by
  have hi : i.val < 394 := i.isLt
  have he : (⟨((ix i).val-1)%394,by change _ < 394;omega⟩ : Suffix) = i := by
    apply Fin.ext
    simp [ix,Nat.mod_eq_of_lt hi]
  rw [grid,he]

theorem permit (reuse : Bool) (x y δ : ℤ) (j : Test) (hd : |δ| ≤ 34)
    (hv : y ≡ x + 128 * (units reuse * j.val) + δ [ZMOD 2^32])
    (h : closeTo 262144 (factor reuse * y)) :
    closeTo 262212 (factor reuse * x + 256*j.val) := by
  rw [show factor reuse * x + 256*j.val =
    factor reuse * (x + 128 * (units reuse * j.val)) by cases reuse <;>
      norm_num [factor,units] <;> ring]
  refine close_rewind reuse h ⟨δ,hd,?_⟩ (by decide)
  simpa only [add_sub_cancel_left] using hv.sub_right (x+128*(units reuse*j.val))

theorem product_flag {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]
    (P : ι → α → Prop) (b : ℝ) (h : ∀ i, (𝔼 u, flag (P i u)) ≤ b) :
    (𝔼 y : ι → α, flag (∀ i, P i (y i))) ≤ b^(Fintype.card ι) := by
  have hp (y : ι → α) : flag (∀ i, P i (y i)) = ∏ i, flag (P i (y i)) := by
    by_cases hy : ∀ i, P i (y i)
    · simp [hy]
    rw [flag_false hy]
    obtain ⟨i,hi⟩ := not_forall.mp hy
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (flag_false hi)).symm
  have he : (𝔼 y : ι → α, ∏ i, flag (P i (y i))) = ∏ i, 𝔼 u, flag (P i u) := by
    simp only [Fintype.expect_eq_sum_div_card,Finset.prod_div_distrib,
      Fintype.prod_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]
  simp only [hp,he]
  refine (Finset.prod_le_prod₀
    (fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _) (fun i _ => h i)).trans ?_
  rw [Finset.prod_const,Finset.card_univ]

set_option exponentiation.threshold 1024 in
theorem grid_bound {α : Type} [Fintype α] [Nonempty α] {f : α → Poly}
    (h : Spreads f) (reuse : Bool) : (𝔼 a, flag (fitsAll reuse 262144 (f a))) ≤ 1/2^980 := by
  obtain ⟨g,hg⟩ := h
  choose e he using fun y => hg (grid reuse y)
  apply perm_bound _ e
  intro a
  refine le_trans ?_ ((product_flag (fun i (j : Test) =>
    closeTo 262212 (factor reuse * g a (ix i) + 256*j.val)) _ (fun i => at_most _)).trans ?_)
  · apply Finset.expect_le_expect
    intro y _
    apply monoFlag
    intro h i
    obtain ⟨δ,hd,hv⟩ := he y a (ix i)
    rw [grid_at] at hv
    exact permit reuse _ _ δ _ hd hv (h i)
  rw [Fintype.card_fin,show switched stock = 394 by rfl]
  norm_num

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

module
public import FormalProof4FHE.TFHE.PBSDoubleDigit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Double
open Triple.Dormant

variable (s : Setup stock) (t : Twiddles) (r : RowWords)
  (v : Vector) (j : Fin 2048)

def refTrial := reference s v j (keyErrors r) t
def result (R : RingTape) :=
  let c := extractCipher ((refTrial s t r v j).state R stock.n)
  Native.combine .nand c c

def still (v : Vector) :=
  ∀ i, nearest ((v (pos false i)).val:ℤ) 5 % 2048 = 0

theorem still_bound : (𝔼 u, flag (still u)) ≤ 1/2^80 := by
  apply perm_bound _ (fun y => Equiv.addRight (offsetVec y))
  intro u
  apply unique_average
  · intro y z hy hz
    funext i
    apply Fin.ext
    let k := pos false i
    have hs (x : Angles) :
        nearest ((u + offsetVec x) k).val 5 ≡
        nearest (u k).val 5 + (x i).val [ZMOD 2048] := by
      refine nearest_mod _ _ (offsetVec x k) ?_ _ (offset_pos false i x)
      simp [Z]
    have h₁ := hs y
    have h₂ := hs z
    have h₃ : nearest ((u + offsetVec y) k).val 5 % 2048 = 0 := hy i
    have h₄ : nearest ((u + offsetVec z) k).val 5 % 2048 = 0 := hz i
    unfold Int.ModEq at h₁ h₂
    omega
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  decide

theorem active_start (h : ¬ still v) : (refTrial s t r v j).started stock.n := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  refine ⟨pos false i,(pos false i).isLt,initial_live _ _ ?_⟩
  have he : (refTrial s t r v j).addr.mask = lift v := pilot_mask s v j _
  rw [angle,he]
  exact hi

theorem inactive :
    (𝔼 u, 𝔼 R, flag (¬ active (result s t r u j R))) ≤ 1/2^68 := by
  refine le_trans (b := 𝔼 u, (flag (still u) + 1/2^69)) ?_ ?_
  · apply Finset.expect_le_expect
    intro u _
    by_cases h : still u
    · rw [flag_true h]
      apply Finset.expect_le Finset.univ_nonempty
      intro R _
      unfold flag
      split <;> norm_num
    let p := refTrial s t r u j
    rw [flag_false h,zero_add]
    exact fixed_bound p p rfl (Or.inl ⟨rfl,active_start s t r u j h⟩)
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact (add_le_add_left still_bound _).trans (by norm_num)

variable (k : Secret) (bits : Fin 1 → Bool) (e : Fin 1 → Word)
def conflict (m : MasksIn 1) (R : RingTape) :=
  ¬ active (result (secret k) t r v j R) ∨
    parity (firstQuery k bits e m) = parity (result (secret k) t r v j R)

theorem conflict_bound :
    (𝔼 u, 𝔼 R, 𝔼 m, flag (conflict t r u j k bits e m R)) ≤ 1/2^67 := by
  refine le_trans (b := 𝔼 u, 𝔼 R,
    (flag (¬ active (result (secret k) t r u j R)) + 1/2^80)) ?_ ?_
  · apply Finset.expect_le_expect
    intro u _
    apply Finset.expect_le_expect
    intro R _
    have hh := parity_bound k bits e (result (secret k) t r u j R)
    refine le_trans ?_ (add_le_add_right hh _)
    conv_rhs =>
      lhs
      rw [← Fintype.expect_const (ι := MasksIn 1) (a := flag (¬ active (result (secret k) t r u j R)))]
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun _ _ => flag_union id
  simp only [Finset.expect_add_distrib,Fintype.expect_const]
  exact (add_le_add_left (inactive (secret k) t r j) _).trans (by norm_num)

theorem any_cell :
    (𝔼 u, 𝔼 R, 𝔼 m, flag (∃ z, conflict t r u z k bits e m R)) ≤ 1/2^56 := by
  refine le_trans (b := 𝔼 u, 𝔼 R, 𝔼 m, ∑ z, flag (conflict t r u z k bits e m R)) ?_ ?_
  · apply Finset.expect_le_expect
    intro u _
    apply Finset.expect_le_expect
    intro R _
    apply Finset.expect_le_expect
    intro m _
    by_cases h : ∃ z, conflict t r u z k bits e m R
    · rw [flag_true h]
      obtain ⟨z,hz⟩ := h
      exact (flag_true hz).symm.le.trans (Finset.single_le_sum
        (f := fun i => flag (conflict t r u i k bits e m R))
        (fun _ _ => flag_nonneg _) (Finset.mem_univ z))
    rw [flag_false h]
    exact Finset.sum_nonneg fun _ _ => flag_nonneg _
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun z _ => conflict_bound t r z k bits e)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

end Circuit.Double
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

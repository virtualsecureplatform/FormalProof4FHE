module
public import FormalProof4FHE.TFHE.PBSThirdRewind
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Double
open Triple.Dormant

def alignedLate (u v : Vector) := ∀ i,
  (nearest (u (pos true i)).val 5 - nearest (v (pos true i)).val 5) % 2048 = 0

theorem aligned_late_bound (v : Vector) :
    (𝔼 u, flag (alignedLate u v)) ≤ 1/2^80 := by
  apply perm_bound _ (fun y => Equiv.addRight (offsetVec y))
  intro u
  apply unique_average
  · intro y z hy hz
    funext i
    apply Fin.ext
    let k := pos true i
    have hs (x : Angles) :
        nearest ((u + offsetVec x) k).val 5 ≡
        nearest (u k).val 5 + (x i).val [ZMOD 2048] := by
      refine nearest_mod _ _ (offsetVec x k) ?_ _ (offset_pos true i x)
      simp [Z]
    have h₁ := hs y
    have h₂ := hs z
    have h₃ : (nearest ((u + offsetVec y) k).val 5 - nearest (v k).val 5) % 2048 = 0 := hy i
    have h₄ : (nearest ((u + offsetVec z) k).val 5 - nearest (v k).val 5) % 2048 = 0 := hz i
    unfold Int.ModEq at h₁ h₂
    omega
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  decide

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (i j : Fin 2048) (v : Vector)
theorem fixed_angles (u : Vector) (hs : ¬ still u) (hm : ¬ alignedLate u v) :
    (𝔼 R, flag (sameBits (result s t r u i R) (result s t r v j R))) ≤ 1/2^69 := by
  obtain ⟨g,hg⟩ := not_forall.mp hs
  obtain ⟨l,hl⟩ := not_forall.mp hm
  let p := refTrial s t r u i
  let q := refTrial s t r v j
  have hp : p.addr.mask = lift u := pilot_mask s u i _
  have hq : q.addr.mask = lift v := pilot_mask s v j _
  apply same_bound p q rfl (pos true l)
  · refine ⟨pos false g,?_,initial_live _ _ ?_⟩
    · simp [pos]; omega
    rw [angle,hp]
    exact hg
  rw [mismatch,angle,angle,hp,hq]
  exact hl

theorem common_bound :
    (𝔼 u, 𝔼 R, flag (sameBits (result s t r u i R) (result s t r v j R))) ≤ 1/2^68 := by
  refine le_trans (b := 𝔼 u, (flag (still u) + flag (alignedLate u v) + 1/2^69)) ?_ ?_
  · apply Finset.expect_le_expect
    intro u _
    by_cases h : still u ∨ alignedLate u v
    · refine le_trans ?_ (le_add_of_nonneg_right (by norm_num))
      refine le_trans ?_ (flag_union (p := still u ∨ alignedLate u v) id)
      rw [flag_true h]
      apply Finset.expect_le Finset.univ_nonempty
      intro R _
      unfold flag
      split <;> norm_num
    exact (fixed_angles s t r i j v u (not_or.mp h).1 (not_or.mp h).2).trans
      (le_add_of_nonneg_left (add_nonneg (flag_nonneg _) (flag_nonneg _)))
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib,Fintype.expect_const]
  exact (add_le_add_left (add_le_add still_bound (aligned_late_bound v)) _).trans (by norm_num)

theorem union_flags {α : Type} [Fintype α] (P : α → Prop) :
    flag (∃ a, P a) ≤ ∑ a, flag (P a) := by
  by_cases h : ∃ a, P a
  · rw [flag_true h]
    obtain ⟨a,ha⟩ := h
    exact (flag_true ha).symm.le.trans (Finset.single_le_sum (f := fun b => flag (P b))
      (fun _ _ => flag_nonneg _) (Finset.mem_univ a))
  rw [flag_false h]
  exact Finset.sum_nonneg fun _ _ => flag_nonneg _

variable (k : Secret) (bits : Fin 1 → Bool) (e : Fin 1 → Word)
def badRelation (m : MasksIn 1) (y z : Cipher) :=
  ¬ active z ∨ sameBits y z ∨ ∃ b, linked (firstQuery k bits e m) y z b

theorem relation_bound (y z : Cipher) :
    (𝔼 m, flag (badRelation k bits e m y z)) ≤
      flag (¬ active z) + flag (sameBits y z) + 1/2^79 := by
  have ht : (𝔼 m, flag (∃ b, linked (firstQuery k bits e m) y z b)) ≤ 1/2^79 := by
    refine le_trans (Finset.expect_le_expect fun m _ =>
      union_flags (fun b => linked (firstQuery k bits e m) y z b)) ?_
    rw [Finset.expect_sum_comm]
    refine (Finset.sum_le_sum (fun b _ => linked_bound k bits e y z b)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    norm_num
  refine le_trans ?_ (add_le_add_right ht _)
  rw [← Fintype.expect_const (ι := MasksIn 1) (a := flag (¬ active z) + flag (sameBits y z)),
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro m _
  exact (flag_union (p := badRelation k bits e m y z)
    (q := ¬ active z ∨ sameBits y z) or_assoc.mpr).trans (add_le_add_left (flag_union id) _)

end Circuit.Double
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

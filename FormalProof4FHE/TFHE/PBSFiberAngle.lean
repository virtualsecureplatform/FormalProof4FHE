module
public import FormalProof4FHE.TFHE.PBSFiberRewind
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
open Double Triple.Dormant
set_option exponentiation.threshold 1024
def point (late : Bool) (i : Fin 92) : RoundIdx :=
  ⟨i.val + (if late then 92 else 0),by change _ < 630; split <;> omega⟩

abbrev Positions := Fin 92 → Fin 2048

def scatter (y : Positions) : Vector := fun i =>
  ⟨32*(y ⟨i.val%92,by omega⟩).val,by omega⟩

theorem offset_point (late : Bool) (i : Fin 92) (y : Positions) :
    (scatter y (point late i)).val = 32*(y i).val := by
  have he : (⟨(point late i).val%92,by omega⟩ : Fin 92) = i := by
    apply Fin.ext
    simp only [point,Fin.val_mk]
    split <;> omega
  simp only [scatter,he]

def aligned (late : Bool) (target : RoundIdx → ℤ) (u : Vector) := ∀ i,
  (nearest (u (point late i)).val 5 - target (point late i)) % 2048 = 0

theorem aligned_bound (late : Bool) (target : RoundIdx → ℤ) :
    (𝔼 u, flag (aligned late target u)) ≤ 1/2^1012 := by
  apply perm_bound _ (fun y => Equiv.addRight (scatter y))
  intro u
  refine (Five.unique_bound _ ?_).trans ?_
  · intro y z hy hz
    funext i
    apply Fin.ext
    let k := point late i
    have hs (x : Positions) :
        nearest ((u + scatter x) k).val 5 ≡
        nearest (u k).val 5 + (x i).val [ZMOD 2048] := by
      refine nearest_mod _ _ (scatter x k) ?_ _ (offset_point late i x)
      simp [Z]
    have h₁ := hs y
    have h₂ := hs z
    have h₃ : (nearest ((u + scatter y) k).val 5 - target k) % 2048 = 0 := hy i
    have h₄ : (nearest ((u + scatter z) k).val 5 - target k) % 2048 = 0 := hz i
    unfold Int.ModEq at h₁ h₂
    omega
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  norm_num

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (i j : Fin 2048) (v : Vector) (reuse : Bool)
theorem fixed_angles (u : Vector) (hs : ¬ aligned false 0 u) (hm : ¬ aligned true (fun i => nearest (v i).val 5) u) :
    (𝔼 R, flag (matchEvent (refTrial s t r u i) (refTrial s t r v j) reuse R)) ≤ 1/2^969 := by
  obtain ⟨g,hg⟩ := not_forall.mp hs
  obtain ⟨l,hl⟩ := not_forall.mp hm
  let p := refTrial s t r u i
  let q := refTrial s t r v j
  have hp : p.addr.mask = lift u := pilot_mask s u i _
  have hq : q.addr.mask = lift v := pilot_mask s v j _
  apply Fiber.fixed_bound p q reuse (common_ref _ _ _ _ _ _ _) (point true l)
  · refine ⟨point false g,?_,initial_live _ _ ?_⟩
    · simp [point]; omega
    rw [angle,hp]
    simp only [Pi.zero_apply,sub_zero] at hg
    exact hg
  rw [mismatch,angle,angle,hp,hq]
  exact hl

theorem common_bound :
    (𝔼 u, 𝔼 R, flag (matchEvent (refTrial s t r u i) (refTrial s t r v j) reuse R)) ≤ 1/2^968 := by
  refine le_trans (b := 𝔼 u, (flag (aligned false 0 u) + flag (aligned true (fun i => nearest (v i).val 5) u) + 1/2^969)) ?_ ?_
  · apply Finset.expect_le_expect
    intro u _
    by_cases h : aligned false 0 u ∨ aligned true (fun i => nearest (v i).val 5) u
    · refine le_trans ?_ (le_add_of_nonneg_right (by norm_num))
      refine le_trans ?_ (flag_union (p := aligned false 0 u ∨ aligned true (fun i => nearest (v i).val 5) u) id)
      rw [flag_true h]
      apply Finset.expect_le Finset.univ_nonempty
      intro R _
      unfold flag
      split <;> norm_num
    exact (fixed_angles s t r i j v reuse u (not_or.mp h).1 (not_or.mp h).2).trans
      (le_add_of_nonneg_left (add_nonneg (flag_nonneg _) (flag_nonneg _)))
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib,Fintype.expect_const]
  exact (add_le_add_left (add_le_add (aligned_bound false 0) (aligned_bound true (fun i => nearest (v i).val 5))) _).trans (by norm_num)


end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

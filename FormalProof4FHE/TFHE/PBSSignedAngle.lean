module
public import FormalProof4FHE.TFHE.PBSSignedRewind
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Signed
open Double Triple.Dormant Fiber

set_option exponentiation.threshold 8192

abbrev Angles := RoundIdx → Fin 2048

def rotate (y : Angles) : Vector := fun i => ⟨32*(y i).val,by omega⟩

def tracks (target : RoundIdx → ℤ) (u : Vector) := ∀ i,
  (nearest (u i).val 5 - target i) % 2048 = 0

theorem tracks_bound (target : RoundIdx → ℤ) :
    (𝔼 u, flag (tracks target u)) ≤ 1/2^6930 := by
  apply perm_bound _ (fun y => Equiv.addRight (rotate y))
  intro u
  refine (Five.unique_bound _ ?_).trans ?_
  · intro y z hy hz
    funext i
    apply Fin.ext
    have hs (x : Angles) :
        nearest ((u + rotate x) i).val 5 ≡
        nearest (u i).val 5 + (x i).val [ZMOD 2048] := by
      refine nearest_mod _ _ (rotate x i) ?_ _ rfl
      simp [Z]
    have h₁ := hs y
    have h₂ := hs z
    have h₃ : (nearest ((u + rotate y) i).val 5 - target i) % 2048 = 0 := hy i
    have h₄ : (nearest ((u + rotate z) i).val 5 - target i) % 2048 = 0 := hz i
    unfold Int.ModEq at h₁ h₂
    omega
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,show stock.n = 630 by rfl]
  norm_num

def traceAt (v : Vector) (p : RoundIdx × Fin 2048) (i : RoundIdx) : ℤ :=
  if i < p.1 then 0 else if i = p.1 then p.2.val else nearest (v i).val 5

def later (v u : Vector) := ∃ g k : RoundIdx, g < k ∧ nearest (u g).val 5 % 2048 ≠ 0 ∧
  (nearest (u k).val 5 - nearest (v k).val 5) % 2048 ≠ 0

theorem earlier (v u : Vector) (hn : ¬ later v u) : ∃ p, tracks (traceAt v p) u := by
  classical
  let S := Finset.univ.filter fun i : RoundIdx => nearest (u i).val 5 % 2048 ≠ 0
  by_cases he : S.Nonempty
  · let g := S.min' he
    have hg := (Finset.mem_filter.mp (S.min'_mem he)).2
    let z : Fin 2048 := (nearest (u g).val 5 : Fin 2048)
    refine ⟨(g,z),fun i => ?_⟩
    simp only [traceAt]
    split
    next hl =>
      rw [sub_zero]
      exact not_not.mp fun h => hl.not_ge (S.min'_le _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h⟩))
    next hl =>
      split
      next hi =>
        subst i
        simp only [z,Fin.val_intCast]
        norm_num
        omega
      next hi => exact not_not.mp fun h => hn ⟨g,i,lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hi),hg,h⟩
  let k : RoundIdx := ⟨629,by decide⟩
  refine ⟨(k,0),fun i => ?_⟩
  have hz : nearest (u i).val 5 % 2048 = 0 := not_not.mp fun h =>
    he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hi : i ≤ k := Nat.le_of_lt_succ i.isLt
  rcases hi.eq_or_lt with h|h
  · subst i
    simp [traceAt,hz]
  simp [traceAt,h,hz]

theorem no_later (v : Vector) :
    (𝔼 u, flag (¬ later v u)) ≤ 1/2^6909 := by
  refine le_trans ?_ ((Four.sum_bound (fun p => tracks (traceAt v p))
    (fun p => tracks_bound _)).trans ?_)
  · exact Finset.expect_le_expect fun u _ => monoFlag (earlier v u)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,show stock.n = 630 by rfl]
  norm_num

end Circuit.Signed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

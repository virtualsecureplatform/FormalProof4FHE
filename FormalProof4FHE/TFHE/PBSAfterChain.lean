module
public import FormalProof4FHE.TFHE.PBSAfter
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.After
open Double
open Triple.Dormant

theorem base_bound (n g : ℕ) (hi : n ≤ 2*g) :
    baseCost n g ≤ (1025 + 4922*(g:ℝ))/2^54 := by
  have hin : (n:ℝ) ≤ 2*g := by exact_mod_cast hi
  have ha : (1:ℝ)/2^630 ≤ 1/2^80 := by gcongr <;> norm_num
  unfold baseCost
  refine (add_le_add_left (add_le_add_left (add_le_add_left
    (add_le_add_right ha _) _) _) _).trans ?_
  linarith [Nat.cast_nonneg (α := ℝ) g]

theorem fewer (os : List Op) (hg : 1 ≤ os.length) : feedbackCount os + 1 ≤ os.length := by
  induction os with
  | nil => simp at hg
  | cons o os ih =>
    rw [feedbackCount,List.length_cons]
    split
    · exact Nat.succ_le_succ (count_le os)
    rename_i h
    have hn : 1 ≤ os.length := by omega
    exact Nat.succ_le_succ (ih hn)

variable {n : ℕ} (t : Twiddles) (bits : Fin (n+1) → Bool) (rows : RowLaws stock)

/-- Pay for key generation once, even on arbitrary reconvergent wiring. -/
theorem joint_excess (os : List Op) (hi : n+1 ≤ 2 * os.length) :
    (stockLaw rows (n+1)).real (Set.ofPred (failed t bits os)) ≤
      (1025 + 4922*(os.length:ℝ) + 9842*feedbackCount os)/2^54 +
        (stockLaw rows (n+1)).real (Set.ofPred (excess t bits os)) := by
  have he : (stockLaw rows (n+1)).real (Set.ofPred (remaining t bits os)) ≤
      feedbackCount os * (4921/2^53) +
        (stockLaw rows (n+1)).real (Set.ofPred (excess t bits os)) := by
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      (add_le_add (extra_bound t bits rows os) (le_refl _)))
    exact fun v h => or_iff_not_imp_left.mpr fun hn => ⟨h,hn⟩
  refine (circuit_bound rows t bits os).trans ((add_le_add_right
    ((residual_bound t bits rows os).trans (add_le_add_right he _)) _).trans ?_)
  rw [← add_assoc]
  refine (add_le_add_left (base_bound _ _ hi) _).trans ?_
  exact le_of_eq (by ring)

theorem joint_sufficient (os : List Op) (hi : n+1 ≤ 2 * os.length)
    (h : (stockLaw rows (n+1)).real (Set.ofPred (excess t bits os)) ≤
      (8817 + 1620*(os.length:ℝ))/2^54) :
    (stockLaw rows (n+1)).real (Set.ofPred (failed t bits os)) ≤ os.length / 2^40 := by
  have hf : (feedbackCount os:ℝ)+1 ≤ os.length := by exact_mod_cast fewer os (by omega)
  refine (joint_excess t bits rows os hi).trans ?_
  linarith

variable (b : Fin 1 → Bool)

def afterFour (d : ℕ) (v : Batch 1) :=
  let s := secret v.1
  let p := Shared.Circuit.source b
  let f := inputs b v.1 v.2.1
  ∃ m, 4 ≤ m ∧ m < d+4 ∧ gap t b (chain m) (0,0) v ∧
    Set.InjOn (tag s t v.2.2 p f) (Set.Iic m)

theorem beyond (d : ℕ) (v : Batch 1) (h : later t b (chain 4) (chain d) v) :
    afterFour t b d v := by
  obtain ⟨a,o,z,he,hg⟩ := h
  have hall : ∀ x ∈ o::z, x = ((0,0) : Op) := by
    intro x hx
    have hm : x ∈ chain d := he.symm ▸ List.mem_append_right a hx
    exact List.eq_of_mem_replicate hm
  have ho := hall o List.mem_cons_self
  subst o
  have hz : z = chain z.length :=
    List.eq_replicate_iff.mpr ⟨rfl,fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩
  have hl := congrArg List.length he
  simp only [chain,List.length_replicate,List.length_append,List.length_cons] at hl
  have ht : z ++ chain 4 = chain (z.length+4) := by
    rw [chain,chain,List.replicate_add]
    exact congrArg (· ++ _) hz
  rw [ht] at hg
  exact ⟨z.length+4,by omega,by omega,hg,distinct _ _ _ _ _ hg.2.2.2.1 hg.2.2.2.2.1⟩

theorem chain_extension (d : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (failed t b (chain (d+4)))) ≤
      (22635 + 14764*(d:ℝ))/2^54 +
        (stockLaw rows 1).real (Set.ofPred (afterFour t b d)) := by
  have h := with_prefix t b rows (chain 4) (chain d)
  have he : chain d ++ chain 4 = chain (d+4) := (List.replicate_add ..).symm
  rw [he,show (chain (d+4)).length = d+4 from List.length_replicate] at h
  refine h.trans (add_le_add ?_ (measureReal_mono (fun v hv => beyond t b d v hv)))
  have hc : (count (chain 4) (chain d):ℝ) ≤ d := by
    exact_mod_cast (count_bound (chain 4) (chain d)).trans_eq List.length_replicate
  have hb := base_bound 1 (d+4) (by omega)
  push_cast at hb
  linarith [Four.remaining_four t b rows]

theorem chain_sufficient (d : ℕ)
    (h : (stockLaw rows 1).real (Set.ofPred (afterFour t b d)) ≤
      (42901+1620*(d:ℝ))/2^54) :
    (stockLaw rows 1).real (Set.ofPred (failed t b (chain (d+4)))) ≤ ((d:ℝ)+4)/2^40 := by
  refine (chain_extension t rows b d).trans ?_
  linarith

end Circuit.After
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

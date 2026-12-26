module
public import FormalProof4FHE.TFHE.PBSCrossCorner
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cross
open Double Triple.Dormant Fiber Slide

variable {n : ℕ}

def col (m : MasksIn n) (i : Suffix) : Column n := fun a => ((m a).2 i).val

def perturb (a b : Fin n) (r : Fin 7) (u : Suffix → Fin 4) : MasksIn n :=
  fun x => (0,fun i => ((corners a b r (u i) x : ℤ):Word))

theorem col_add (a b : Fin n) (r : Fin 7) (u : Suffix → Fin 4) (m : MasksIn n) (i : Suffix)
    (x : Fin n) :
    col (m + perturb a b r u) i x ≡ (col m i + corners a b r (u i)) x [ZMOD 2^32] := by
  simp only [col,perturb,Pi.add_apply,Prod.snd_add,Int.ModEq]
  rw [Fin.val_add,Fin.val_intCast,Int.natCast_emod,Int.natCast_add,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  norm_num [Int.add_emod]

theorem rel_add (s : Finset (Edge n)) (a b : Fin n) (r j : Fin 7) (u : Suffix → Fin 4)
    (m : MasksIn n) (i : Suffix) :
    relation s j (col (m + perturb a b r u) i) =
      relation s j (col m i + corners a b r (u i)) := by
  apply Finset.sum_congr rfl
  intro e _
  exact digit_congr j ((col_add a b r u m i e.1).neg.sub (col_add a b r u m i e.2))

theorem three (P : Fin 4 → Prop) (h : ∃ z, ¬P z) :
    (𝔼 z, flag (P z)) ≤ 3/4 := by
  obtain ⟨k,hk⟩ := h
  refine le_trans (b := 𝔼 z : Fin 4, ((1:ℝ) - if z = k then 1 else 0)) ?_ ?_
  · apply Finset.expect_le_expect
    intro z _
    by_cases he : z = k
    · subst z
      simp [flag,hk]
    simp only [he,↓reduceIte,sub_zero]
    unfold flag
    split <;> norm_num
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_sub_distrib]
  norm_num

def vanishes (s : Finset (Edge n)) (k : ℕ) (m : MasksIn n) :=
  ∀ j : Fin 7, j.val < k → ∀ i, relation s j (col m i) = 0

theorem old_iff (s : Finset (Edge n)) (a b : Fin n) (r : Fin 7) (u : Suffix → Fin 4)
    (m : MasksIn n) : vanishes s r.val (m + perturb a b r u) ↔ vanishes s r.val m := by
  unfold vanishes
  exact forall_congr' fun j => forall_congr' fun hj => forall_congr' fun i => by
    rw [rel_add,old s a b r j hj]

end Circuit.Cross
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

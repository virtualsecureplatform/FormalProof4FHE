import FormalProof4FHE.LWE.GSWOneCircularRecycleUniform

/-! # A table with exactly one entry for each unordered pair -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle
open GSWSelfKey Recycle Reduction TFHE.NoiseBounds GSWSampling

variable {n q : ℕ} [NeZero q]

abbrev Index (n : ℕ) := Fin (n.choose 2)

theorem rank_lt (i j : ℕ) (h : i < j) : j.choose 2 + i < (j+1).choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  change j.choose 2 + i < j + j.choose 2
  omega

def rank (i j : Fin n) (h : i < j) : Index n :=
  ⟨j.val.choose 2 + i.val, (rank_lt _ _ h).trans_le (Nat.choose_le_choose 2 j.isLt)⟩

theorem unique {i j x y : Fin n} (h : i < j) (k : x < y)
    (he : rank i j h = rank x y k) : i = x ∧ j = y := by
  have hv : j.val.choose 2 + i.val = y.val.choose 2 + x.val := congrArg Fin.val he
  rcases lt_trichotomy j.val y.val with hl|hl|hl
  · have := (rank_lt _ _ h).trans_le (Nat.choose_le_choose 2 hl)
    omega
  · rw [hl] at hv
    exact ⟨Fin.ext (Nat.add_left_cancel hv), Fin.ext hl⟩
  · have := (rank_lt _ _ k).trans_le (Nat.choose_le_choose 2 hl)
    omega

theorem covers (c : Index n) : ∃ i j : Fin n, ∃ h : i < j, rank i j h = c := by
  induction n with
  | zero => have := c.isLt; simp at this
  | succ n ih =>
    by_cases h : c.val < n.choose 2
    · obtain ⟨i,j,hij,he⟩ := ih ⟨c.val,h⟩
      exact ⟨i.castSucc,j.castSucc,Fin.castSucc_lt_castSucc_iff.mpr hij,
        Fin.ext (congrArg (@Fin.val (n.choose 2)) he)⟩
    · have hc : c.val < n + n.choose 2 := c.isLt.trans_le (by rw [Nat.choose_succ_succ, Nat.choose_one_right])
      have hi : c.val - n.choose 2 < n := by omega
      refine ⟨⟨_,hi.trans (Nat.lt_succ_self n)⟩,Fin.last n,hi,Fin.ext ?_⟩
      exact Nat.add_sub_of_le (Nat.le_of_not_gt h)

variable (a : ℕ) (s : Fin n → Bool)

def signal (c : Index n) : ZMod q :=
  if ∃ i j : Fin n, ∃ h : i < j, rank i j h = c ∧ s i = true ∧ s j = true
    then -(2 ^ a) else 0

omit [NeZero q] in
theorem signal_rank (i j : Fin n) (h : i < j) :
    signal (q := q) a s (rank i j h) = -(2 ^ a * binaryEmbed s i * binaryEmbed s j) := by
  have he : (∃ x y : Fin n, ∃ k : x < y, rank x y k = rank i j h ∧
      s x = true ∧ s y = true) ↔ s i = true ∧ s j = true := by
    constructor
    · rintro ⟨x,y,k,hk,hs⟩
      obtain ⟨rfl,rfl⟩ := unique k h hk
      exact hs
    · exact fun hs ↦ ⟨i,j,h,rfl,hs⟩
  unfold signal
  simp only [he]
  cases hi : s i <;> cases hj : s j <;> simp [binaryEmbed, hi, hj]

def slot (i j : Fin n) (h : i ≠ j) : Index n :=
  rank (min i j) (max i j) (by
    rcases lt_or_gt_of_ne h with h|h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · simpa [min_eq_right h.le, max_eq_left h.le])

omit [NeZero q] in
theorem signal_slot (i j : Fin n) (h : i ≠ j) :
    signal (q := q) a s (slot i j h) = -(2 ^ a * binaryEmbed s i * binaryEmbed s j) := by
  unfold slot
  rw [signal_rank]
  rcases lt_or_gt_of_ne h with h|h
  · rw [min_eq_left h.le, max_eq_right h.le]
  · rw [min_eq_right h.le, max_eq_left h.le]; ring

def read : Product.Builder q n (n.choose 2) :=
  fun X i j ↦ if h : i ≠ j then (fun k ↦ -X.1 k (slot i j h), X.2 (slot i j h)) else 0

variable (e : Vec q (n.choose 2)) (E : ℕ)

theorem small (he : ∀ i, (LatticeCrypto.centeredRepr (e i)).natAbs ≤ E) (i : Index n) :
    (LatticeCrypto.centeredRepr (e i + signal a s i)).natAbs ≤ E + 2^a := by
  refine (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add (he i) ?_)
  unfold signal
  split
  · rw [LatticeCrypto.centeredRepr_natAbs_neg]
    simpa using centeredRepr_natCast_natAbs_le (q := q) (2 ^ a)
  · simpa using (centeredRepr_natCast_natAbs_le (q := q) 0).trans (Nat.zero_le (2^a))

end FormalProof4FHE.LWE.GSWOneCircular.Triangle

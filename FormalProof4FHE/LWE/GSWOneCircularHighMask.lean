import FormalProof4FHE.LWE.GSWOneCircularHighFamily
import FormalProof4FHE.LWE.GSWOneCircularPrefix

/-! # A mask translation for the unrandomized suffix of the triangle -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.High
open GSWSelfKey Recycle Restriction Prediction

variable {q d h : ℕ} [NeZero q] (a j : ℕ) (s : Bits d)
local notation "N" => d.choose 2

/-- Column (u,v) adds the weight at coordinate u if the larger bit v is set. -/
def adjust : Masks q d N := fun u c ↦
  if c.val < j then 0 else
    if ∃ v : Fin d, ∃ huv : u < v, Triangle.rank u v huv = c ∧ s v = true
    then 2^a else 0

omit [NeZero q] in
theorem adjust_rank (u v : Fin d) (huv : u < v) (i : Fin d) :
    adjust (q := q) a j s i (Triangle.rank u v huv) =
      if (Triangle.rank u v huv).val < j then 0 else
        if i = u then 2^a * binaryEmbed s v else 0 := by
  have iff' : (∃ t : Fin d, ∃ hit : i < t, Triangle.rank i t hit = Triangle.rank u v huv ∧
      s t = true) ↔ i = u ∧ s v = true := by
    constructor
    · rintro ⟨t,hit,he,ht⟩
      obtain ⟨rfl,rfl⟩ := Triangle.unique hit huv he
      exact ⟨rfl,ht⟩
    · rintro ⟨rfl,hv⟩
      exact ⟨v,huv,rfl,hv⟩
  unfold adjust
  simp only [iff']
  by_cases hi : i = u <;> cases hv : s v <;> simp [binaryEmbed, hi, hv]

omit [NeZero q] in
theorem adjust_phase (z : Vec q N) :
    vecMul (binaryEmbed s) (adjust a j s) + Triangle.signal a s + shift a j z =
      shift a j (z + offset s) := by
  funext c
  obtain ⟨u,v,huv,rfl⟩ := Triangle.covers c
  simp only [Pi.add_apply, vecMul, dotProduct, adjust_rank]
  by_cases hc : (Triangle.rank u v huv).val < j
  · have hx := congrFun (absorb a s z) (Triangle.rank u v huv)
    simpa [shift, hc, Nat.lt_succ_of_lt (Triangle.rank u v huv).isLt] using hx.symm
  · simp [shift, hc, Triangle.signal_rank, mul_ite]
    ring

theorem known_bit (hh : h ≤ d) (x : Bits h) (b : Bits (d-h)) (v : Fin d) (hv : h ≤ v.val) :
    join (Prefix.splitAt hh) Bool (x,b) v =
      join (Prefix.splitAt hh) Bool (fun _ ↦ false,b) v := by
  obtain ⟨t,rfl⟩ := (Prefix.splitAt hh).surjective v
  cases t with
  | inl i =>
    change h ≤ i.val at hv
    omega
  | inr i => simp [join]

omit [NeZero q] in
theorem adjust_known (hh : h ≤ d) (hj : h.choose 2 ≤ j) (x : Bits h) (b : Bits (d-h)) :
    adjust (q := q) a j (join (Prefix.splitAt hh) Bool (x,b)) =
      adjust a j (join (Prefix.splitAt hh) Bool (fun _ ↦ false,b)) := by
  ext i c
  obtain ⟨u,v,huv,rfl⟩ := Triangle.covers c
  rw [adjust_rank, adjust_rank]
  by_cases hc : (Triangle.rank u v huv).val < j
  · simp [hc]
  have hv : h ≤ v.val := by
    by_contra! hl
    exact hc (((Triangle.rank_lt _ _ huv).trans_le (Nat.choose_le_choose 2 hl)).trans_le hj)
  simp only [binaryEmbed, known_bit hh x b v hv]

end FormalProof4FHE.LWE.GSWOneCircular.High

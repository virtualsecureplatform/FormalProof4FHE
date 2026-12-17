import FormalProof4FHE.LWE.GSWOneCircularMaskTransportMedianPivot

/-! # Comparing the computed scalar and pivot to arbitrary row offsets -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.WeightTicket.Median
open Mixed.Normal Hint.Gram

variable {q n r : ℕ} [NeZero q] (X : BatchTranscript (ZMod q) n r)
  (C : Hint.Equation.Certificate n r) (u v : Fin n) (W : ℕ)

local notation "D" => forget C.mixed
local notation "R" => remainder X C u v W

omit [NeZero q] in
theorem sum_mod (i j : Fin n) (h : i ≠ j) :
    ((R i j + R j i : ℤ) : ZMod (q^2)) =
    ((sym X D u v W i j + C.multiplier i + C.multiplier j : ℤ) : ZMod (q^2)) := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨-(C.mixed.quad.shift i j + C.mixed.quad.shift j i),?_⟩
  simp only [remainder, Mixed.residual, Fraction.delta, sym, raw, forget, h, h.symm,
    ite_false, Nat.cast_pow]
  ring

theorem edge (t i j : Fin n) (h : i < j) :
    (upper X D u v W t (C.multiplier t) i j).natAbs ≤
      ((R i j).natAbs + (R j i).natAbs) +
        ((R i t).natAbs + (R t i).natAbs) + ((R j t).natAbs + (R t j).natAbs) := by
  rw [upper]
  split
  next hx =>
    let g := fun a b ↦ R a b + R b a
    have he : ((g i j - g i t - g j t : ℤ) : ZMod (q^2)) =
        ((reduced X D u v W t i j - 2*C.multiplier t : ℤ) : ZMod (q^2)) := by
      unfold g
      rw [Int.cast_sub, Int.cast_sub, sum_mod _ _ _ _ _ i j h.ne,
        sum_mod _ _ _ _ _ i t hx.2.1, sum_mod _ _ _ _ _ j t hx.2.2]
      unfold reduced
      push_cast
      ring
    unfold Mixed.Normal.center
    rw [← he]
    exact (TFHE.NoiseBounds.centeredRepr_intCast_natAbs_le _).trans
      ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add
        ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add
          (Int.natAbs_add_le _ _) (Int.natAbs_add_le _ _))) (Int.natAbs_add_le _ _)))
  exact Nat.zero_le _

def loadAt (t : Fin n) := ∑ i, ((R i t).natAbs + (R t i).natAbs)

theorem at_pivot (t : Fin n) :
    objective X D u v W ≤ total R + n * loadAt X C u v W t := by
  let f := fun i j ↦ (upper X D u v W t (C.multiplier t) i j).natAbs
  let g := fun i j ↦ (R i j).natAbs + ((R i t).natAbs + (R t i).natAbs)
  have hs (i j : Fin n) (h : i < j) : f i j + f j i ≤ g i j + g j i := by
    have hz : f j i = 0 := by simp [f, upper, not_lt.mpr h.le]
    rw [hz, add_zero]
    refine (edge X C u v W t i j h).trans ?_
    unfold g
    omega
  refine (least X D u v W t (C.multiplier t)).trans ((pair_sum_le f g ?_).trans ?_)
  · intro i j
    rcases lt_trichotomy i j with h|h|h
    · exact hs i j h
    · subst j; simp [f, upper]
    · rw [add_comm, add_comm (g i j)]
      exact hs j i h
  · simp [g, Finset.sum_add_distrib, total, loadAt, ← Finset.mul_sum, mul_add]

theorem approx :
    objective X D u v W ≤ 3 * total R := by
  let f := loadAt X C u v W
  obtain ⟨t,_,ht⟩ := Finset.univ.exists_min_image f ⟨u,Finset.mem_univ _⟩
  have h : n * f t ≤ ∑ i, f i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) ht
  have he : (∑ i, f i) = total R + total R := by
    unfold f loadAt total
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ (R j i).natAbs)]
  refine (at_pivot X C u v W t).trans ?_
  rw [he] at h
  change _ + n * f t ≤ _
  omega

end FormalProof4FHE.LWE.GSWOneCircular.WeightTicket.Median

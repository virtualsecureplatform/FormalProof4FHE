import FormalProof4FHE.LWE.GSWOneCircularMaskTransportSharedFamily

/-! # Finite candidate sets for the scalar of the weight-ticket correction -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.WeightTicket.Median
open Mixed.Normal

variable {ι : Type} (S : Finset ι) (a : ι → ℤ)

def line (x : ℤ) := ∑ i ∈ S, (a i - 2*x).natAbs

theorem neighbor (x : ℤ) (h : ∀ i ∈ S, 1 < (a i - 2*x).natAbs) :
    line S a (x-1) + line S a (x+1) = 2 * line S a x := by
  unfold line
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have := h i hi
  omega

theorem endpoint (hs : S.Nonempty) :
    ∃ y : ℤ, line S a y ≤ line S a 0 ∧ ∃ i ∈ S, (a i - 2*y).natAbs ≤ 1 := by
  let B : ℤ := (line S a 0 : ℤ) + 1
  let T := Finset.Icc (-B) B
  have ht : (0:ℤ) ∈ T := Finset.mem_Icc.mpr (by unfold B; omega)
  obtain ⟨z,hz,hmin⟩ := T.exists_min_image (line S a) ⟨0,ht⟩
  let U := T.filter fun x ↦ line S a x = line S a z
  have hu : U.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩
  let y := U.min' hu
  obtain ⟨_,he⟩ := Finset.mem_filter.mp (U.min'_mem hu)
  change line S a y = line S a z at he
  have hy := he.le.trans (hmin 0 ht)
  refine ⟨y,hy,?_⟩
  by_contra! h
  obtain ⟨i,hi⟩ := hs
  have aux (x : ℤ) : (a i - 2*x).natAbs ≤ line S a x :=
    Finset.single_le_sum (f := fun j ↦ (a j - 2*x).natAbs) (fun _ _ ↦ Nat.zero_le _) hi
  have ha := aux 0
  have hb := (aux y).trans hy
  have left : y - 1 ∈ T := Finset.mem_Icc.mpr (by unfold B; omega)
  have right : y + 1 ∈ T := Finset.mem_Icc.mpr (by unfold B; omega)
  have hx : line S a (y-1) = line S a z := by
    have := neighbor S a y h
    have := hmin _ left
    have := hmin _ right
    omega
  have : y ≤ y-1 := U.min'_le _ (Finset.mem_filter.mpr ⟨left,hx⟩)
  omega

variable (q : ℕ) [NeZero q]

def cost (x : ℤ) := ∑ i ∈ S, (center q (a i - 2*x)).natAbs

/-- The extra period handles odd q as well. -/
def options : Finset ℤ :=
  insert 0 ((S ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2))).image fun p ↦
    (a p.1 + (p.2.1.val : ℤ) * (q:ℤ)^2 + p.2.2.val) / 2)

omit [NeZero q] in
theorem count : (options S a q).card ≤ 1 + 4 * S.card := by
  unfold options
  refine (Finset.card_insert_le _ _).trans ?_
  refine (Nat.add_le_add_right Finset.card_image_le _).trans ?_
  simp [Nat.mul_comm, Nat.add_comm]

theorem rounded (i : ι) (hi : i ∈ S) (x : ℤ)
    (h : (center q (a i - 2*x)).natAbs ≤ 1) :
    ∃ y ∈ options S a q, (2*y : ZMod (q^2)) = 2*x := by
  let e := center q (a i - 2*x)
  let z := shiftBy q (a i - 2*x)
  have hz : (q:ℤ)^2 * z = a i - 2*x - e := reconstruct (q := q) _
  let b : Fin 2 := ⟨(z % 2).toNat,by omega⟩
  let c : Fin 2 := if e = -1 then 1 else 0
  let y := (a i + (b.val:ℤ) * (q:ℤ)^2 + c.val) / 2
  refine ⟨y, Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(i,b,c),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩),?_⟩
  have he : e.natAbs ≤ 1 := h
  have hb : (b.val:ℤ) = z % 2 := by simp [b, Int.toNat_of_nonneg (Int.emod_nonneg z (by decide : (2:ℤ) ≠ 0))]
  have ha : a i + (b.val:ℤ) * (q:ℤ)^2 =
      2 * (x + (q:ℤ)^2 * (z / 2 + z % 2)) + e := by
    rw [hb]
    have hk : z = z % 2 + 2 * (z / 2) := (Int.emod_add_mul_ediv z 2).symm
    linear_combination -hz + (q:ℤ)^2 * hk
  have hy : y = x + (q:ℤ)^2 * (z / 2 + z % 2) := by
    unfold y
    rw [ha]
    unfold c
    split <;> simp only [Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero] <;> omega
  have hc : (y : ZMod (q^2)) = x := by
    rw [hy, Int.cast_add, Int.cast_mul, ← Nat.cast_pow, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero]
  rw [hc]

theorem dominates (x : ℤ) :
    ∃ y ∈ options S a q, cost S a q y ≤ cost S a q x := by
  by_cases hs : S.Nonempty
  · let b := fun i ↦ center q (a i - 2*x)
    obtain ⟨z,hz,i,hi,hn⟩ := endpoint S b hs
    have h (j : ι) : (center q (a j - 2*(x+z))).natAbs ≤ (b j - 2*z).natAbs := by
      have he : ((b j - 2*z : ℤ) : ZMod (q^2)) = ((a j - 2*(x+z) : ℤ) : ZMod (q^2)) := by
        rw [Int.cast_sub, show (b j : ZMod (q^2)) = ((a j - 2*x : ℤ) : ZMod (q^2))
          from (LatticeCrypto.centeredRepr_intCast _).symm]
        push_cast
        ring
      have ht := TFHE.NoiseBounds.centeredRepr_intCast_natAbs_le (q := q^2) (b j - 2*z)
      rw [he] at ht
      exact ht
    obtain ⟨y,hy,he⟩ := rounded S a q i hi (x+z) ((h i).trans hn)
    refine ⟨y,hy,le_trans (b := line S b z) ?_ (hz.trans ?_)⟩
    · refine Finset.sum_le_sum fun j _ ↦ ?_
      have hc : ((a j - 2*y : ℤ) : ZMod (q^2)) = ((a j - 2*(x+z) : ℤ) : ZMod (q^2)) := by
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, he]
      unfold center
      rw [hc]
      exact h j
    · simp [line,cost,b]
  · refine ⟨0,Finset.mem_insert_self _ _,?_⟩
    simp [cost,Finset.not_nonempty_iff_eq_empty.mp hs]

def best : ℤ :=
  let U := options S a q
  let L := (U.image (cost S a q)).min' (Finset.Nonempty.image
    ⟨0,Finset.mem_insert_self _ _⟩ _)
  if h : (U.filter fun y ↦ cost S a q y = L).Nonempty then
    (U.filter fun y ↦ cost S a q y = L).min' h
  else 0

theorem optimal (x : ℤ) : cost S a q (best S a q) ≤ cost S a q x := by
  let U := options S a q
  have hu : U.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  let V := U.image (cost S a q)
  have hv : V.Nonempty := hu.image _
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (V.min'_mem hv)
  have h : (U.filter fun z ↦ cost S a q z = V.min' hv).Nonempty :=
    ⟨y,Finset.mem_filter.mpr ⟨hy,he⟩⟩
  have hb : cost S a q (best S a q) = V.min' hv := by
    unfold best
    dsimp only
    rw [dite_eq_left h]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  obtain ⟨z,hz,hc⟩ := dominates S a q x
  rw [hb]
  exact (V.min'_le _ (Finset.mem_image_of_mem _ hz)).trans hc

end FormalProof4FHE.LWE.GSWOneCircular.WeightTicket.Median

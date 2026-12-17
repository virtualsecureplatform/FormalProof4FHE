import FormalProof4FHE.LWE.GSWOneCircularHintLineRescale

/-! # Optimizing the multiplier and solving the dyadic congruence -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Rescale
open Mixed.Normal IntervalCover RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {q n r : ℕ} [NeZero q] (X : BatchTranscript (ZMod q) n r)
  (D : Data n r) (u v : Fin n) (W : ℕ) (a : Fin n → ℤ) (K N E : ℕ)

theorem baseline (hn : 0 < N) :
    objective X D u v W a (N*K) E ≤
      objective X D u v W a K E := by
  have hb := bill_mul (q := q) D 1 a K N E hn
  have he : times D 1 = D := by simp [times]
  rw [he,one_mul] at hb
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hb _)) _) _

theorem dyadic (b t : ℕ) (h : ¬ 2^(b+1) ∣ t) :
    ∃ m : ℕ, m < 2^(2*b) ∧ ((m*t:ℕ) : ZMod (2^(2*b))) = ((2^b : ℕ) : ZMod (2^(2*b))) := by
  obtain ⟨l,c,hc,he⟩ := Nat.exists_eq_two_pow_mul_odd (show t ≠ 0 by
    rintro rfl
    exact h (dvd_zero _))
  have hl : l ≤ b := by
    by_contra! hh
    exact h (he ▸ (dvd_mul_of_dvd_left (pow_dvd_pow 2 hh) c) : 2^(b+1) ∣ t)
  have hu : IsUnit (c : ZMod (2^(2*b))) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hc.coprime_two_right.pow_right _
  let z := (c : ZMod (2^(2*b)))⁻¹ * 2^(b-l)
  refine ⟨z.val,z.val_lt,?_⟩
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,he,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  unfold z
  rw [Nat.cast_ofNat, mul_comm _ (c : ZMod (2^(2*b)))]
  rw [show ∀ (x y z w : ZMod (2^(2*b))), x*y*(z*w) = x*z*(w*y) from
    fun x y z w ↦ by ring, ZMod.inv_mul_of_unit _ hu, one_mul,← pow_add,Nat.add_sub_of_le hl]

theorem solve {k : ℕ} (hk : Ready k) (t : ℕ) (ht : ¬ 2*factorBits k^2 ∣ t) :
    ∃ m : ℕ, m < factorBits k^4 ∧
      ((m*(t*precision k):ℕ) : ZMod (modulus k)) =
        ((2^levelAt k : ℕ) : ZMod (modulus k)) := by
  have hN : 2^(2*(2*bits k)) = factorBits k^4 := by
    unfold factorBits
    rw [← pow_mul]
    exact congrArg (fun i : ℕ ↦ (2:ℕ)^i) (by omega)
  have hW : 2^(2*bits k) * precision k = 2^levelAt k := by
    have hb := hk.2
    have hh : scale k ≤ scale k ^ 2 := Nat.le_self_pow (by decide) _
    unfold precision levelAt
    rw [← pow_add]
    exact congrArg (fun i : ℕ ↦ (2:ℕ)^i) (by omega)
  have hd : ¬ 2^(2*bits k+1) ∣ t := by
    rw [pow_succ, mul_comm 2 (bits k),pow_mul,mul_comm _ 2]
    exact ht
  obtain ⟨m,hm,he⟩ := dyadic (2*bits k) t hd
  refine ⟨m,lt_of_lt_of_eq hm hN,?_⟩
  rw [← hW,← mul_assoc, ← sub_eq_zero, ← Int.cast_natCast (m*t*precision k),
    ← Int.cast_natCast (2^(2*bits k)*precision k),
    ← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd, ← accuracy hk, ← hN,
    Nat.cast_mul (2^(2*(2*bits k))) (precision k), Nat.cast_mul (m*t) (precision k),
    Nat.cast_mul (2^(2*bits k)) (precision k),← sub_mul]
  apply mul_dvd_mul_right
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    he, sub_self]

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Rescale

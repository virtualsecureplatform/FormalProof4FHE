import FormalProof4FHE.LWE.GSWOneCircularProduct

/-! # Obstruction to a single invertible two-sided pivot

In dimension two one can cancel both diagonal coefficients by linear terms
and invert the public cross coefficient. The remaining noise is a multiple
of the full weight and is nonzero whenever both errors are units. -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Pivot

variable {q : ℕ}

def correction (a b c d y z u s t : ZMod q) :=
  u * (y * z + (a * c - a * z - c * y) * s + (b * d - b * z - d * y) * t)

theorem residual (a b c d e f u s t : ZMod q) (hs : s * s = s) (ht : t * t = t) :
    correction a b c d (a*s + b*t + e) (c*s + d*t + f) u s t +
      u * (a*d + b*c) * s * t = u * e * f := by
  unfold correction
  linear_combination -u * a * c * hs - u * b * d * ht

theorem multiple_gap (W : ℕ) [NeZero W] (hw : W ∣ q) (x : ZMod q)
    (hx : x ≠ 0) (hm : (W : ZMod q) ∣ x) :
    W ≤ (LatticeCrypto.centeredRepr x).natAbs := by
  by_contra! h
  have hd : (W : ℤ) ∣ LatticeCrypto.centeredRepr x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    let π := ZMod.castHom hw (ZMod W)
    rw [← map_intCast π, ← LatticeCrypto.centeredRepr_intCast x]
    obtain ⟨v, hv⟩ := hm
    rw [hv, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using h)
  apply hx
  rw [LatticeCrypto.centeredRepr_intCast x, hz, Int.cast_zero]

theorem failure (W : ℕ) [NeZero W] (hw : W ∣ q) (hne : (W : ZMod q) ≠ 0)
    (a b c d e f s t : ZMod q) (hs : s * s = s) (ht : t * t = t)
    (v : (ZMod q)ˣ) (hv : (v : ZMod q) * (a*d + b*c) = 1)
    (he : IsUnit e) (hf : IsUnit f) :
    W ≤ (LatticeCrypto.centeredRepr
      (correction a b c d (a*s + b*t + e) (c*s + d*t + f) ((W : ZMod q) * (v : ZMod q)) s t +
        (W : ZMod q) * s * t)).natAbs := by
  have hr := residual a b c d e f ((W : ZMod q) * (v : ZMod q)) s t hs ht
  rw [mul_assoc (W : ZMod q) (v : ZMod q) (a*d + b*c), hv, mul_one] at hr
  rw [hr, mul_assoc (W : ZMod q) (v : ZMod q) e, mul_assoc]
  apply multiple_gap W hw _ _ (dvd_mul_right _ _)
  exact fun h ↦ hne (((v.isUnit.mul he).mul hf).mul_right_cancel (h.trans (zero_mul _).symm))

end FormalProof4FHE.LWE.GSWOneCircular.Pivot

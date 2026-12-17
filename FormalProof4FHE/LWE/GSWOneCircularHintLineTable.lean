import FormalProof4FHE.LWE.GSWOneCircularHintLineRank

/-! # Public checks for the shared factor on the entire stored key -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank
open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product
open Mixed Carry TFHE.NoiseBounds

structure Table (n r : ℕ) where
  left : Fin n → ℤ
  right : Fin n → Fin n → Fin r → ℤ
  base : Fin n → Fin n → Witness n r

abbrev Input (k m : ℕ) := BatchTranscript (ZMod (modulus k)) (dimension k) m

variable {r : ℕ → ℕ} (F : ∀ k, Input k (r k) → Table (dimension k) (r k)) (L : ℕ → ℕ)

def intercept (k : ℕ) : Builder (modulus k) (dimension k) (r k) := fun X i j ↦
  let C := F k X
  output X (extend (C.base i j) C.left (C.right i j))

def direction (k : ℕ) : Builder (modulus k) (dimension k) (r k) := fun X i j ↦
  slope X ((F k X).right i j)

def passes (k : ℕ) (X : Input k (r k)) :=
  let C := F k X
  ∀ i j, i ≠ j →
    (∑ t, (C.right i j t).natAbs * narrowPrecision k) ≤ L k ∧
    Valid X (C.base i j) i j (2^levelAt k) C.left (C.right i j)
      (narrowPrecision k) (precision k / 2)

noncomputable def rateAt (k : ℕ) :=
  Pr[fun x ↦ passes F L k x.2 | Pair.instanceDraw (dimension k) (r k) (narrow k)].toReal

theorem rate_le (k : ℕ) :
    rateAt F L k ≤ chance (intercept F) (direction F) L k := by
  apply ENNReal.toReal_mono probEvent_ne_top
  apply probEvent_mono
  rintro ⟨s,X⟩ hx hp
  have he (t : Fin (r k)) : (Carry.error s X t).natAbs ≤ narrowPrecision k := by
    simp only [Pair.instanceDraw, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hx
    obtain ⟨_, _, A, _, e, he, rfl, rfl⟩ := hx
    simp only [Carry.error, Pi.add_apply, add_sub_cancel_left]
    exact narrow_support_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he t)
  let C := F k X
  let z : ZMod (modulus k) := (scalar s C.left : ZMod (modulus k))
  refine ⟨z.val, z.val_lt, ?_⟩
  intro i j hij
  obtain ⟨hb,hv⟩ := hp i j hij
  constructor
  · change (LatticeCrypto.centeredRepr
      (value (GSWSelfKey.binaryEmbed s) (slope X (C.right i j)))).natAbs ≤ L k
    rw [slope_value]
    exact (centeredRepr_intCast_natAbs_le _).trans ((drift_bound s X _ _ he).trans hb)
  · rw [ZMod.natCast_zmod_val]
    have h := correct s X (C.base i j) i j (2^levelAt k) C.left (C.right i j)
      _ _ he hv
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    exact (Nat.mul_le_mul_left 2 h).trans (Nat.mul_div_le (precision k) 2)

theorem circular_of_table (P Q : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hl : ∀ᶠ k in Filter.atTop, L k ≤ Q.eval k)
    (hp : ∀ᶠ k in Filter.atTop, 1 ≤ ((P.eval k:ℕ):ℝ) * rateAt F L k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (Hint.gap (r := r) (I := Grid L) (family (intercept F) (direction F) L)
        (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  apply circular_of_line (intercept F) (direction F) L P Q D hl _ hz hc
  filter_upwards [hp] with k h
  exact h.trans (mul_le_mul_of_nonneg_left (rate_le F L k) (Nat.cast_nonneg _))

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank

import FormalProof4FHE.LWE.GSWOneCircularTangentPooled

/-! # Finite error of the adaptive comparison for the entire stored key -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path.Block.Pooled
open Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

noncomputable def statistical (k : ℕ) :=
  let n := dimension k
  let C := Recycle.cost (n.choose 2) (count k)
  (Core.floodCost dimension k + C (Fintype.card (Vec (modulus k) n))) +
    (C (Fintype.card (Col (modulus k) n)) + overhead (count k) k)

theorem statistical_decay :
    negligible (fun k ↦ ENNReal.ofReal (statistical k)) := by
  have lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ dimension k :=
    Filter.Eventually.of_forall fun _ ↦ min_le_left _ _
  have hv := Core.hash_negligible lo (fun k ↦ Fintype.card (Vec (modulus k) (dimension k))) (by
    intro k
    simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.pow_le_pow_right (NeZero.pos _) (Nat.le_succ _))
  have hc := Core.hash_negligible lo (fun k ↦ Fintype.card (Col (modulus k) (dimension k))) (by
    intro k
    simp only [Col, Vec, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, pow_succ, le_refl])
  exact negligible_ofReal_add (negligible_ofReal_add (Core.flood_negligible Slot.same) hv)
    (negligible_ofReal_add hc native_overhead_negligible)

variable {u v : ℕ → ℕ} (fit : ∀ k, u k ≤ dimension k) (liftDim : ∀ k, u k ≤ v k)
  (D : ∀ k, ViewObserver k)
  (J : ∀ k, Prediction.Bits (dimension k) → Vec (modulus k) (dimension k) →
    Fin (dimension k-u k+1))

theorem transfer (k : ℕ) (hk : 7 ≤ k) :
    |SingleScale.fullGap D k - (|Tangent.response D k|)| ≤ statistical k + zeroCost D k := by
  rw [← table_eq]
  refine (Core.comparison (Slot.full k) (cutoff k) (native k) (publicSamples k)
    (narrow k) (wideRadius k) (retries k) (D k) (tolerance k) (narrowPrecision k)
    rfl (Product.scale_bound k (by omega)) (narrow_support_bound k)
    (SingleScale.tolerance_bound k hk)).trans ?_
  rw [statistical]
  rw [add_assoc (_ + _) (_ + _) (zeroCost D k), add_assoc _ (overhead _ _) _,
    add_comm (overhead _ _) _]
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  refine (zero_narrow (dimension k) (narrow k) (wideRadius k) (retries k)
    (narrow_support_bound k) (liftObserver (native k) (dimension k) (publicSamples k) (D k))).trans
      (add_le_add le_rfl ?_)
  unfold overhead Reduction.loss
  gcongr
  exact Nat.le_add_right _ _

theorem finite (k : ℕ) (hk : 7 ≤ k) :
    |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
      (|Block.residual D J k|)| ≤ statistical k +
        Real.sqrt (((dimension k-u k+1 : ℕ) : ℝ) * 16 *
          (2^(v k-u k) * expense fit liftDim D k)) := by
  have hb := bound (narrow k) (fit k) (zeroReduction D k) (cutoff k)
    (High.observer Slot.full D k) (liftDim k) (J k)
  let L : ℝ := ((dimension k-u k+1 : ℕ) : ℝ)
  change (anchor D J k)^2 + L * 2 * (zeroCost D k)^2 ≤
    L * 2 * (4 * (2^(v k-u k) * expense fit liftDim D k)) at hb
  have hl : 1 ≤ L := by unfold L; norm_cast; omega
  have hs : zeroCost D k + |anchor D J k| ≤ Real.sqrt
      (L * 16 * (2^(v k-u k) * expense fit liftDim D k)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hb, sq_nonneg (zeroCost D k - |anchor D J k|),
      sq_abs (anchor D J k), mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (zeroCost D k)),
      sq_nonneg (zeroCost D k)]
  refine (abs_sub_le _ |Tangent.response D k| _).trans ?_
  have hr := abs_abs_sub_abs_le (Tangent.response D k) (Block.residual D J k)
  rw [difference] at hr
  refine (add_le_add (transfer D k hk) hr).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl hs

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path.Block.Pooled

import FormalProof4FHE.LWE.GSWOneCircularSwitchBand

/-! # Removing large coefficients relative to their endpoint weights -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active.Energy.Mixed.Code.Band.Density
open GSWSampling Restriction Prediction Extrapolate Interaction Layers.Paired
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n m d k : ℕ}

variable (D : ViewObserver k)

noncomputable def cost (k : ℕ) (z : Flags (dimension k)) :=
  (Averaged.factorMean k z * Ball.weightAt (k+1) (owners z).card)^2 /
    (2:ℝ)^(owners z).card

noncomputable def portion (z : Flags (dimension k)) :=
  (2:ℝ)^(owners z).card * (coefficient (typical D) z)^2

theorem factor (z : Flags (dimension k)) :
    (filtered D z)^2 = portion D z * cost k z := by
  unfold filtered spectrum Averaged.applyMean portion cost
  field_simp

theorem nonneg (z : Flags (dimension k)) : 0 ≤ cost k z := by
  unfold cost
  positivity

noncomputable def threshold := Real.sqrt (Energy.total D)

theorem threshold_sq : (threshold D)^2 = Energy.total D :=
  Real.sq_sqrt (by unfold Energy.total; positivity)

noncomputable def heavy (S : Finset (Flags (dimension k))) :=
  S.filter (fun z ↦ threshold D * cost k z < |filtered D z|)

set_option maxHeartbeats 500000 in
theorem point (z : Flags (dimension k)) (hz : threshold D * cost k z < |filtered D z|) :
    Energy.total D * cost k z < portion D z := by
  have hp : 0 < cost k z := by
    refine lt_of_le_of_ne (nonneg z) fun h ↦ ?_
    have he := factor D z
    rw [← h,mul_zero] at he
    rw [← h,mul_zero,show filtered D z = 0 from sq_eq_zero_iff.mp he,abs_zero] at hz
    exact lt_irrefl _ hz
  have hs := pow_lt_pow_left₀ hz (by unfold threshold; positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,threshold_sq,sq_abs,factor,sq (cost k z),← mul_assoc] at hs
  exact lt_of_mul_lt_mul_right hs hp.le

set_option maxHeartbeats 500000 in
theorem budget (S : Finset (Flags (dimension k))) : price (heavy D S) ≤ 1 := by
  by_cases he : (heavy D S).Nonempty
  · have h : Energy.total D * price (heavy D S) < Energy.total D := by
      change Energy.total D * (∑ z ∈ heavy D S, cost k z) < ∑ z, portion D z
      rw [Finset.mul_sum]
      refine lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty he fun z hz ↦
        point D z (Finset.mem_filter.mp hz).2) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ by unfold portion; positivity)
    exact le_of_lt (lt_of_mul_lt_mul_left (by rwa [mul_one]) (by unfold Energy.total; positivity))
  · simp [price,Finset.not_nonempty_iff_eq_empty.mp he]

noncomputable def light (S : Finset (Flags (dimension k))) := S \ heavy D S

theorem light_bound (S : Finset (Flags (dimension k))) (z : Flags (dimension k))
    (hz : z ∈ light D S) : |filtered D z| ≤ threshold D * cost k z := by
  obtain ⟨hi,ho⟩ := Finset.mem_sdiff.mp hz
  exact le_of_not_gt fun h ↦ ho (Finset.mem_filter.mpr ⟨hi,h⟩)

theorem approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (L : ∀ k, ViewObserver k) (hd : Small L P)
    {r : ℕ → ℕ} (A : ∀ k, Family (r k) (dimension k) (cubic k))
    (N : Polynomial ℕ) (hn : ∀ k, 2^(r k) ≤ N.eval k)
    (x : ∀ k, Flags (dimension k) → Bits (r k)) :
    negligible (fun k ↦ ENNReal.ofReal (𝔼 E,
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k) -
        (2:ℝ)^(r k) * abs (∑ z ∈ light (L k) (selected (A k) E (x k E)), filtered (L k) z)|)) := by
  refine Band.prune hl L hd A N hn x (fun k E ↦ heavy (L k) (selected (A k) E (x k E)))
    (fun _ _ ↦ Finset.filter_subset _ _) 1 ?_
  intro k
  rw [Polynomial.eval_one,Nat.cast_one]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦ budget _ _

noncomputable def halfMass (S : Finset (Flags (dimension k))) :=
  ∑ z ∈ light D S, Real.sqrt (cost k z * |filtered D z|)

theorem half_bound (S : Finset (Flags (dimension k))) :
    |∑ z ∈ light D S, filtered D z| ≤ Real.sqrt (threshold D) * halfMass D S := by
  rw [halfMass,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz ↦ ?_)
  rw [← Real.sqrt_mul (by unfold threshold; positivity),← mul_assoc]
  refine (Real.sqrt_sq (abs_nonneg (filtered D z))).symm.le.trans (Real.sqrt_le_sqrt ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (light_bound D S z hz) (abs_nonneg _)

theorem small_root {P : Polynomial ℕ} (hl : Hard cubic)
    (L : ∀ k, ViewObserver k) (hd : Small L P) :
    negligible (fun k ↦ ENNReal.ofReal (Real.sqrt (threshold (L k)))) := by
  have ht : negligible (fun k ↦ ENNReal.ofReal (threshold (L k))) := by
    apply SearchFiber.decay_of_square (fun k ↦ threshold (L k)) (fun _ ↦ Real.sqrt_nonneg _)
    simp_rw [threshold_sq]
    exact Energy.negligible_total hl L hd
  apply SearchFiber.decay_of_square (fun k ↦ Real.sqrt (threshold (L k))) (fun _ ↦ Real.sqrt_nonneg _)
  have he (k) : (Real.sqrt (threshold (L k)))^2 = threshold (L k) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  simp_rw [he]
  exact ht

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def groups (S : Finset (Flags (dimension k))) (g : Flags (dimension k) → I) :=
  ∑ i : I,
    let T := (light D S).filter (fun z ↦ g z = i)
    Real.sqrt (price T * |∑ z ∈ T, filtered D z|)

theorem grouped_bound (S : Finset (Flags (dimension k))) (g : Flags (dimension k) → I) :
    |∑ z ∈ light D S, filtered D z| ≤ Real.sqrt (threshold D) * groups D S g := by
  rw [← Finset.sum_fiberwise _ g,groups,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  let T := (light D S).filter (fun z ↦ g z = i)
  have h : |∑ z ∈ T, filtered D z| ≤ threshold D * price T := by
    rw [price,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz ↦
      light_bound D S z (Finset.mem_filter.mp hz).1)
  change |∑ z ∈ T, filtered D z| ≤ Real.sqrt (threshold D) *
    Real.sqrt (price T * |∑ z ∈ T, filtered D z|)
  rw [← Real.sqrt_mul (by unfold threshold; positivity),← mul_assoc]
  refine (Real.sqrt_sq (abs_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem security_of_bound {P : Polynomial ℕ} (hl : Hard cubic)
    (L : ∀ k, ViewObserver k) (hd : Small L P)
    {r : ℕ → ℕ} (A : ∀ k, Family (r k) (dimension k) (cubic k))
    (N : Polynomial ℕ) (hn : ∀ k, 2^(r k) ≤ N.eval k)
    (x : ∀ k, Flags (dimension k) → Bits (r k))
    (B : ∀ k, Flags (dimension k) → ℝ)
    (hb : ∀ k E, |∑ z ∈ light (L k) (selected (A k) E (x k E)), filtered (L k) z| ≤
      Real.sqrt (threshold (L k)) * B k E)
    (Q : Polynomial ℕ)
    (hq : ∀ k, (𝔼 E, B k E) ≤ ((Q.eval k : ℕ) : ℝ)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k))) := by
  refine negligible_of_le ?_ (negligible_add (approximation hl L hd A N hn x)
    (negligible_polynomial_mul (small_root hl L hd) (N * Q)))
  intro k
  simp only [Pi.add_apply]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  let a := advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k)
  let f := fun E ↦ (2:ℝ)^(r k) *
    abs (∑ z ∈ light (L k) (selected (A k) E (x k E)), filtered (L k) z)
  have ht : a ≤ (𝔼 E, |a - f E|) + (𝔼 E, f E) := by
    rw [← Finset.expect_add_distrib]
    refine Finset.le_expect Finset.univ_nonempty fun E _ ↦ ?_
    exact sub_le_iff_le_add.mp (le_abs_self _)
  refine ht.trans (add_le_add le_rfl ?_)
  unfold f
  rw [← Finset.mul_expect,Polynomial.eval_mul,Nat.cast_mul,mul_assoc,mul_comm ((Q.eval k : ℕ) : ℝ)]
  refine mul_le_mul (by exact_mod_cast hn k) ?_
    (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
  refine (Finset.expect_le_expect fun E _ ↦ hb k E).trans ?_
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (hq k) (Real.sqrt_nonneg _)

theorem security_of_halfMass {P : Polynomial ℕ} (hl : Hard cubic)
    (L : ∀ k, ViewObserver k) (hd : Small L P)
    {r : ℕ → ℕ} (A : ∀ k, Family (r k) (dimension k) (cubic k))
    (N : Polynomial ℕ) (hn : ∀ k, 2^(r k) ≤ N.eval k)
    (x : ∀ k, Flags (dimension k) → Bits (r k))
    (Q : Polynomial ℕ)
    (hq : ∀ k, (𝔼 E, halfMass (L k) (selected (A k) E (x k E))) ≤ ((Q.eval k : ℕ) : ℝ)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k))) := by
  exact security_of_bound hl L hd A N hn x _ (fun k E ↦ half_bound _ _) Q hq

theorem security_of_groups {P : Polynomial ℕ} (hl : Hard cubic)
    (L : ∀ k, ViewObserver k) (hd : Small L P)
    {r : ℕ → ℕ} (A : ∀ k, Family (r k) (dimension k) (cubic k))
    (N : Polynomial ℕ) (hn : ∀ k, 2^(r k) ≤ N.eval k)
    (x : ∀ k, Flags (dimension k) → Bits (r k))
    {J : ℕ → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    (g : ∀ k, Flags (dimension k) → Flags (dimension k) → J k)
    (Q : Polynomial ℕ)
    (hq : ∀ k, (𝔼 E, groups (L k) (selected (A k) E (x k E)) (g k E)) ≤ ((Q.eval k : ℕ) : ℝ)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k))) := by
  exact security_of_bound hl L hd A N hn x _ (fun k E ↦ grouped_bound _ _ (g k E)) Q hq

theorem threshold_le_one : threshold D ≤ 1 := by
  have he : Energy.total D ≤ 1 := by
    refine (Energy.bound D).trans (Finset.expect_le Finset.univ_nonempty fun a _ ↦ ?_)
    exact Finset.expect_le Finset.univ_nonempty fun s _ ↦ bounded D s a
  simpa only [threshold,Real.sqrt_one] using Real.sqrt_le_sqrt he

theorem cover_bound (S T : Finset (Flags (dimension k)))
    (hc : ∀ z ∈ light D S, filtered D z ≠ 0 → z ∈ T) :
    halfMass D S ≤ price T := by
  let U := (light D S).filter (fun z ↦ filtered D z ≠ 0)
  have hu : U ⊆ T := by
    intro z hz
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hz
    exact hc z hs hn
  have he : halfMass D S = ∑ z ∈ U, Real.sqrt (cost k z * |filtered D z|) := by
    unfold halfMass U
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : filtered D z = 0 <;> simp [hz]
  rw [he]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := cost k) hu
    (fun z _ _ ↦ nonneg z))
  refine Finset.sum_le_sum fun z hz ↦ ?_
  have hl := (light_bound D S z (Finset.mem_filter.mp hz).1).trans
    (mul_le_of_le_one_left (nonneg z) (threshold_le_one D))
  exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hl (nonneg z))).trans_eq
    (by rw [← sq,Real.sqrt_sq (nonneg z)])

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active.Energy.Mixed.Code.Band.Density

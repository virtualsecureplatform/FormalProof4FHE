import FormalProof4FHE.LWE.GSWOneCircularSwitchPaired

/-! # Averaging the parity restrictions over balanced partitions -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Layers.Paired.Averaged
open Restriction Prediction Extrapolate Interaction
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {k : ℕ}

noncomputable def factorAt (e : PartitionAt k) (z : Flags (dimension k)) :=
  if k+1 ≤ (misses (family e 0) z).card ∧ k+1 ≤ (misses (family e 1) z).card then
    GridRecursion.prob (k+1) ((k+1)^2) (misses (family e 1) z).card *
      GridRecursion.prob (k+1) ((k+1)^2) (misses (family e 0) z).card
  else 0

noncomputable def factorMean (k : ℕ) (z : Flags (dimension k)) :=
  𝔼 e : PartitionAt k, factorAt e z

theorem interval (e : PartitionAt k) (z : Flags (dimension k)) :
    factorAt e z ∈ Set.Icc (0:ℝ) 1 := by
  have h (u : Fin 2) := weight_interval (family e u) (r := k+1) le_rfl z
  unfold factorAt
  split
  · exact ⟨mul_nonneg (h 1).1 (h 0).1,(mul_le_of_le_one_left (h 0).1 (h 1).2).trans (h 0).2⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem cap (hk : 2 ≤ k+1) (z : Flags (dimension k)) :
    |factorMean k z| ≤ Internal.Shuffle.cap ((k+1)^2) (k+1) (edgesOf z) := by
  classical
  let V := Internal.survivorsAt ((k+1)^2) (cubic k) (k+1) (edgesOf z)
  have hd : (k+1)^2 * cubic k + 4*(k+1) ≤ dimension k := by
    rw [← Interaction.size,cubic,sourceDimension,scale]
    have hp : 4*(k+1) ≤ (k+1)^5 := by
      rw [show 5 = 4+1 by decide,pow_succ]
      exact Nat.mul_le_mul_right _ ((by decide : 4 ≤ 2^4).trans (Nat.pow_le_pow_left hk _))
    linarith
  refine le_trans ?_ (Internal.Shuffle.fraction_le _ (cubic k) _ _ (by positivity)
    (by unfold cubic; positivity) hd)
  refine (Finset.abs_expect_le _ _).trans ?_
  rw [Fintype.expect_eq_sum_div_card]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ ∑ e : PartitionAt k, if e ∈ V then (1:ℝ) else 0 := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      split
      · exact (abs_of_nonneg (interval e z).1).trans_le (interval e z).2
      next he =>
        unfold factorAt
        split
        next h =>
          exact (he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            h.1.trans (Finset.card_le_card (subset _ _)),
            h.2.trans (Finset.card_le_card (subset _ _))⟩)).elim
        · simp
    _ = (V.card : ℝ) := by simp

variable (f : Flags (dimension k) → ℝ)

noncomputable def applyMean (k : ℕ) (g : Flags (dimension k) → ℝ) (z : Flags (dimension k)) :=
  g z * factorMean k z

theorem evaluation (a : Flags (dimension k)) :
    transform (applyMean k f) a =
      𝔼 e : PartitionAt k, Sides.residual 1 (k+1)
        (table (family e 0) (family e 1) (fun z ↦ (Parity.walsh z a : ℝ) * f z)) := by
  simp only [formula _ _ _ (le_refl ((k+1)^2)),surviving,Finset.sum_filter,
    Finset.expect_sum_comm,transform,applyMean,factorMean,Finset.mul_expect]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  refine Finset.expect_congr rfl fun e _ ↦ ?_
  unfold factorAt
  split <;> simp [mul_assoc]

theorem stable {b : ℝ} (hb : 0 ≤ b) (h : ∀ a, |transform f a| ≤ b)
    (a : Flags (dimension k)) :
    |transform (applyMean k f) a| ≤ ((2*(k+1)+1 : ℕ) : ℝ)^2 * b := by
  let : Nonempty (PartitionAt k) := ⟨Internal.partition k⟩
  rw [evaluation]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun e _ ↦ ?_)
  refine Internal.Shuffle.grid_bound _ _ (by omega) _ hb fun S T ↦ ?_
  let g := fun z ↦ (Parity.walsh z a : ℝ) * f z
  have hg (u : Flags (dimension k)) : |transform g u| ≤ b := by
    simpa only [transform,g,multiplicative,mul_assoc] using h (Parity.combine u a)
  have he := contract (family e 1) (project (family e 0) g S)
    (contract (family e 0) g hg S) T Parity.emptyBits
  simpa [transform,Parity.walsh,Parity.emptyBits,Parity.bitSign,table,mass,g] using he

noncomputable def shiftedCoeff (k : ℕ) (D : ViewObserver k) (x z : Flags (dimension k)) :=
  coefficient (edgeGap k D) (Parity.combine x z)

theorem transformed (D : ViewObserver k) (x a : Flags (dimension k)) :
    transform (shiftedCoeff k D x) a = (Parity.walsh a x : ℝ) * edgeGap k D a := by
  have comm (w : Flags (dimension k)) : Parity.walsh w a = Parity.walsh a w := by
    simp [Parity.walsh,Bool.and_comm]
  rw [← inversion (edgeGap k D) a,Finset.mul_sum,transform]
  refine Fintype.sum_equiv (Parity.flipBy x) _ _ fun z ↦ ?_
  change (Parity.walsh z a : ℝ) * coefficient (edgeGap k D) (Parity.combine x z) =
    (Parity.walsh a x : ℝ) * (Parity.walsh (Parity.combine x z) a * coefficient (edgeGap k D) (Parity.combine x z))
  rw [comm z,comm (Parity.combine x z),multiplicative]
  rcases Parity.unit a x with h|h <;> simp [h]

theorem one_step {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (c : Check (dimension k) (cubic k)) (a : Flags (dimension k)),
      (𝔼 t, |transform f (Parity.combine a (cut c t))|) ≤ b)
    (a : Flags (dimension k)) :
    |transform f a - transform (applyMean k f) a| ≤ ((2*(k+1)+1 : ℕ) : ℝ)^2 * b := by
  let : Nonempty (PartitionAt k) := ⟨Internal.partition k⟩
  let g := fun z ↦ (Parity.walsh z a : ℝ) * f z
  have hg (c : Check (dimension k) (cubic k)) (u : Flags (dimension k)) :
      (𝔼 t, |transform g (Parity.combine u (cut c t))|) ≤ b := by
    have he (v : Flags (dimension k)) : transform g v = transform f (Parity.combine v a) := by
      simp only [transform,g,multiplicative,mul_assoc]
    have ha (v : Flags (dimension k)) :
        Parity.combine (Parity.combine u v) a = Parity.combine (Parity.combine u a) v := by
      funext i
      simp only [Parity.combine]
      cases u i <;> cases v i <;> cases a i <;> rfl
    simp only [he,ha]
    exact h _ _
  rw [evaluation,← Finset.expect_const (s := (Finset.univ : Finset (PartitionAt k)))
    Finset.univ_nonempty (transform f a),← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun e _ ↦ ?_)
  rw [formula _ _ _ (le_refl ((k+1)^2))]
  exact error _ _ g (Nat.succ_pos k) le_rfl hb hg

noncomputable def power (k : ℕ) (g : Flags (dimension k) → ℝ) (j : ℕ) (z : Flags (dimension k)) :=
  g z * factorMean k z ^ j

theorem propagate {b : ℝ} (hb : 0 ≤ b) (j : ℕ)
    (h : ∀ a, |transform f a - transform (power k f j) a| ≤ b) (a : Flags (dimension k)) :
    |transform (applyMean k f) a - transform (power k f (j+1)) a| ≤
      ((2*(k+1)+1 : ℕ) : ℝ)^2 * b := by
  have he (g u : Flags (dimension k) → ℝ) (w : Flags (dimension k)) :
      transform (g-u) w = transform g w - transform u w := by
    simp [transform,mul_sub,Finset.sum_sub_distrib]
  have hi := stable (f - power k f j) hb (by intro w; rw [he]; exact h w) a
  have hx : applyMean k (f - power k f j) = applyMean k f - power k f (j+1) := by
    funext z
    simp [applyMean,power,sub_mul,pow_succ,mul_assoc]
  rw [hx,he] at hi
  exact hi

theorem uniform {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) (j : ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (x a : Flags (dimension k)),
        |transform (shiftedCoeff k (D k) x) a -
          transform (power k (shiftedCoeff k (D k) x) j) a| ≤ ε k := by
  obtain ⟨b,hb,h⟩ := Partial.uniform P hl
  induction j with
  | zero =>
    refine ⟨fun _ ↦ 0,by simp only [ENNReal.ofReal_zero]; exact negligible_zero,?_⟩
    intro k x a
    simp [power,transform]
  | succ j ih =>
    obtain ⟨δ,hδ,hj⟩ := ih
    refine ⟨fun k ↦ ((2*(k+1)+1 : ℕ) : ℝ)^2 * (b k + δ k),?_,?_⟩
    · refine negligible_of_le ?_ (negligible_polynomial_mul (negligible_ofReal_add hb hδ)
        ((2*(Polynomial.X+1)+1)^2))
      intro k
      rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one,
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_pow]
    intro k x a
    have hb0 : 0 ≤ b k := by
      let c := family (k := k) (Internal.partition k) 0 ⟨0,by positivity⟩
      exact (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
        (h k _ (hd k) c.layout Parity.emptyBits _ c.complete)
    have hg (c : Check (dimension k) (cubic k)) (u : Flags (dimension k)) :
        (𝔼 t, |transform (shiftedCoeff k (D k) x) (Parity.combine u (cut c t))|) ≤ b k := by
      have he (v : Flags (dimension k)) :
          |transform (shiftedCoeff k (D k) x) v| =
            |transform (coefficient (edgeGap k (D k))) v| := by
        rw [transformed,transform,inversion]
        rcases Parity.unit v x with hv|hv <;> simp [hv]
      simp only [he,shifted]
      exact h k _ (hd k) c.layout u _ c.complete
    simp only [mul_add]
    exact (abs_sub_le _ _ _).trans (add_le_add
      (one_step _ hb0 hg a) (propagate _ ((abs_nonneg _).trans (hj k x a)) j (hj k x) a))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Layers.Paired.Averaged

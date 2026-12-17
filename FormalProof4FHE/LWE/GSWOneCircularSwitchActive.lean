import FormalProof4FHE.LWE.GSWOneCircularSwitchCombined

/-! # Restricting the reflected phase to the active coordinates of the secret -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active
open Restriction Prediction Extrapolate Interaction Layers.Paired GSWSelfKey GSWSampling
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n k : ℕ}

def ones (s : Bits n) : Groups n := Finset.univ.filter fun i ↦ s i = true

theorem moment (n : ℕ) (x : ℝ) : (𝔼 s : Bits n, x^(ones s).card) = ((x+1)/2)^n := by
  let e : Groups n ≃ Bits n :=
    ⟨fun S i ↦ decide (i ∈ S),ones,by intro S; ext; simp [ones],by intro s; funext i; simp [ones]⟩
  have he (S : Groups n) : ones (e S) = S := e.symm_apply_apply S
  rw [Fintype.expect_eq_sum_div_card, ← e.sum_comp (fun s ↦ x^(ones s).card),div_pow]
  simp only [he,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  simpa using Fintype.sum_pow_mul_eq_add_pow (Fin n) x (1:ℝ)

theorem ratio (m : ℕ) (hm : 2 ≤ m) (a : ℝ) (ha : (m:ℝ)*a = 1) (hp : 0 < a) :
    ((1+a)^2)^m ≤ (1+2*a)^m * (1+2*a) := by
  have hu : a ≤ 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ m by exact_mod_cast hm) hp.le]
  have hq : 0 ≤ 1-a^2 := by nlinarith
  have hlo : 1-a ≤ (1-a^2)^m := by
    have h := one_add_mul_le_pow (show -2 ≤ -(a^2) by nlinarith) m
    rw [← sub_eq_add_neg,mul_neg,← sub_eq_add_neg] at h
    rwa [sq a,← mul_assoc,ha,one_mul,← sq] at h
  have he : (1+a)^2*(1-a^2) ≤ 1+2*a := by
    nlinarith [show 0 ≤ a^3 by positivity,show 0 ≤ a^4 by positivity]
  have h := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hq) he m
  rw [mul_pow] at h
  calc
    _ ≤ ((1+a)^2)^m * ((1-a^2)^m * (1+2*a)) :=
      le_mul_of_one_le_right (by positivity) (by
        nlinarith [mul_le_mul_of_nonneg_right hlo (show 0 ≤ 1+2*a by positivity)])
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (by positivity)

def ceiling (r : ℕ) := r^5 + 2*r^3

theorem concentration (r : ℕ) (hr : 2 ≤ r) (hn : n = 2*r^5) :
    (𝔼 s : Bits n, if ceiling r < (ones s).card then (1:ℝ) else 0) ≤ (1/2:ℝ)^r := by
  let a : ℝ := ((r^2 : ℕ) : ℝ)⁻¹
  have hp : 0 < a := by unfold a; positivity
  have ha : ((r^2 : ℕ) : ℝ)*a = 1 := mul_inv_cancel₀ (by positivity)
  let x := 1+2*a
  have hx : 1 ≤ x := by unfold x; linarith
  have hx0 : 0 < x := by linarith
  have h2 : (2:ℝ) ≤ x^(r^2) := by
    refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ 2*a by linarith) (r^2))
    linarith
  refine le_trans (b := 𝔼 s : Bits n, x^(ones s).card / x^(ceiling r))
    (Finset.expect_le_expect fun s _ ↦ ?_) ?_
  · split
    next h => exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ hx h.le)
    · positivity
  rw [← Finset.expect_div,moment,div_le_iff₀ (by positivity),hn,
    show (x+1)/2 = 1+a by unfold x; ring]
  have h3 : (2:ℝ)^r ≤ x^(r^3) := by
    rw [show 3 = 2+1 from rfl,pow_succ r 2,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h2 _
  have h5 : r^5 = r^2 * r^3 := pow_add r 2 3
  calc
    _ = (((1+a)^2)^(r^2))^(r^3) := by rw [← pow_mul,← h5,← pow_mul]
    _ ≤ (x^(r^2) * x)^(r^3) := pow_le_pow_left₀ (by positivity)
      (ratio _ (by nlinarith) a ha hp) _
    _ = x^(r^5) * x^(r^3) := by rw [mul_pow,← pow_mul,← h5]
    _ ≤ _ := by
      rw [one_div,inv_pow,← div_eq_inv_mul,le_div_iff₀ (by positivity),ceiling,pow_add,
        two_mul,pow_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity))
        (by positivity)

def lower (n : ℕ) : Oriented.Plan n := fun _ ↦ true

noncomputable def conditional (D : ViewObserver k) (s : Bits (dimension k))
    (a : Flags (dimension k)) :=
  𝔼 b, 𝔼 B, Switch.response a (native k) (publicSamples k) (whole (dimension k))
    (fresh k) D Parity.emptyBits s b B

theorem noop (a : Flags n) : toggle a Parity.emptyBits = a := by
  funext i
  simp [toggle,Parity.emptyBits]

noncomputable def typical (D : ViewObserver k) (a : Flags (dimension k)) :=
  𝔼 s, if ceiling (k+1) < (ones s).card then 0 else conditional D s a

theorem unchanged (D : ViewObserver k) (s : Bits (dimension k)) (a : Flags (dimension k))
    (u : Triangle.Index (dimension k)) (hu : s (Half.pair u).1 = false) :
    conditional D s (Prediction.toggle u a) = conditional D s a := by
  have he : products (q := modulus k) (Prediction.toggle u a) s = products a s := by
    funext v
    by_cases hv : v = u
    · subst v
      simp [products,binaryEmbed,hu]
    · simp [products,Prediction.toggle,hv]
  simp only [conditional,Switch.response,noop,gamePhase,he]

theorem vanish (D : ViewObserver k) (s : Bits (dimension k)) (z : Flags (dimension k))
    (hn : ¬ used (lower _) Parity.emptyBits z ⊆ ones s) :
    coefficient (conditional D s) z = 0 := by
  obtain ⟨i,hi,hf⟩ := Finset.not_subset.mp hn
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
  have hs : s (Half.pair u).1 = false := by simpa [ones,Oriented.owner,lower] using hf
  have hz : z u = true := by simpa [Ball.diffSet,Parity.emptyBits] using hu
  have neg (a : Flags (dimension k)) :
      Parity.walsh z (Prediction.toggle u a) = -Parity.walsh z a := by
    unfold Parity.walsh
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase _ (fun j ↦ Parity.bitSign (z j && a j)) (Finset.mem_univ u)]
    have he : (∏ j ∈ Finset.univ.erase u, Parity.bitSign (z j && Prediction.toggle u a j)) =
        ∏ j ∈ Finset.univ.erase u, Parity.bitSign (z j && a j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [Prediction.toggle,(Finset.mem_erase.mp hj).1]
    rw [he]
    cases ha : a u <;> simp [Prediction.toggle,hz,ha,Parity.bitSign]
  let f := fun a ↦ (Parity.walsh z a : ℝ) * conditional D s a
  have h : (𝔼 a, -f a) = 𝔼 a, f a := by
    refine Fintype.expect_equiv (Prediction.toggle u) _ _ fun a ↦ ?_
    simp [f,neg,unchanged D s a u hs]
  rw [Finset.expect_neg_distrib] at h
  change (𝔼 a, f a) = 0
  linarith

theorem upper (D : ViewObserver k) (z : Flags (dimension k))
    (h : ceiling (k+1) < (used (lower _) Parity.emptyBits z).card) :
    coefficient (typical D) z = 0 := by
  unfold typical coefficient
  simp only [Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_eq_zero fun s _ ↦ ?_
  by_cases hs : ceiling (k+1) < (ones s).card
  · simp [hs]
  · simp only [ite_eq_right hs]
    exact vanish D s z fun hv ↦ hs (h.trans_le (Finset.card_le_card hv))

theorem size_eq (k : ℕ) : dimension k = 2*(k+1)^5 := by
  rw [← Interaction.size,sourceDimension,scale]
  ring

theorem bounded (D : ViewObserver k) (s : Bits (dimension k)) (a : Flags (dimension k)) :
    |conditional D s a| ≤ 1 := by
  have h (X : ProbComp Bool) : Pr[= true | X].toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one
  unfold conditional
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_)
  unfold Switch.response score
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (h _),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (h _)⟩

noncomputable def budget (k : ℕ) :=
  2 * ((count k:ℝ) * (1/2:ℝ)^retries k) + (1/2:ℝ)^k

theorem small : negligible (fun k ↦ ENNReal.ofReal (budget k)) := by
  refine negligible_ofReal_add ?_ DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_le ?_
    (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible (2 * rowPolynomial))
  intro k
  rw [Polynomial.eval_mul, Polynomial.eval_ofNat, rowPolynomial_eval, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul 2, Nat.cast_ofNat, mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  unfold retries scale
  nlinarith

theorem close (hk : 1 ≤ k) (D : ViewObserver k) (a : Flags (dimension k)) :
    |edgeGap k D a - typical D a| ≤ budget k := by
  let G := accept (native k) (publicSamples k) D (whole (dimension k)) (fresh k)
    (gamePhase a (native k) (publicSamples k) (whole (dimension k))) -
      score (zero (native k) (dimension k) (publicSamples k) (fresh k)) D
  refine (abs_sub_le _ G _).trans (add_le_add ?_ ?_)
  · unfold G edgeGap
    rw [sub_sub_sub_cancel_right]
    exact Switch.transfer _ _ _ _ _ _ _
  have he : G = 𝔼 s, conditional D s a := by
    have h := Switch.mean a (native k) (publicSamples k) (whole (dimension k))
      (fresh k) D Parity.emptyBits
    rw [noop] at h
    exact h
  rw [he,typical,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_
    ((concentration (k+1) (by omega) (size_eq k)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k))))
  refine Finset.expect_le_expect fun s _ ↦ ?_
  split
  · simpa using bounded D s a
  · simp

noncomputable def spectrum (D : ViewObserver k) :=
  Averaged.applyMean k (coefficient (typical D))

theorem difference (hk : 1 ≤ k) (D : ViewObserver k) (a : Flags (dimension k)) :
    |transform (scaled D Parity.emptyBits) a - transform (spectrum D) a| ≤
      ((2*(k+1)+1 : ℕ) : ℝ)^2 * budget k := by
  let f := coefficient (edgeGap k D) - coefficient (typical D)
  have he (g h : Flags (dimension k) → ℝ) (u : Flags (dimension k)) :
      transform (g-h) u = transform g u - transform h u := by
    simp [transform,mul_sub,Finset.sum_sub_distrib]
  have hf (u : Flags (dimension k)) : |transform f u| ≤ budget k := by
    unfold f
    rw [he,transform,transform,inversion,inversion]
    exact close hk D u
  have hb := Averaged.stable f ((abs_nonneg _).trans (hf a)) hf a
  have hi : Averaged.applyMean k f = scaled D Parity.emptyBits - spectrum D := by
    have hz (z : Flags (dimension k)) : Parity.combine Parity.emptyBits z = z := by
      funext i
      simp [Parity.combine,Parity.emptyBits]
    funext z
    simp only [Averaged.applyMean,f,Pi.sub_apply,sub_mul,scaled,hz,spectrum]
  rw [hi,he] at hb
  exact hb

open scoped Classical in
noncomputable def band (D : ViewObserver k) :=
  ∑ z ∈ Finset.univ.filter (fun z : Flags (dimension k) ↦
      reach (k+1) < (used (lower _) Parity.emptyBits z).card ∧
      (used (lower _) Parity.emptyBits z).card ≤ ceiling (k+1) ∧
      Internal.hasMatching (k+1) (edgesOf z)),
    spectrum D z * Ball.weightAt (k+1) (used (lower _) Parity.emptyBits z).card

theorem band_eq (D : ViewObserver k) :
    weighted (lower _) (transform (spectrum D)) Parity.emptyBits (k+1) = band D := by
  classical
  simp only [weighted,band,Finset.sum_filter,inverse]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hs : (used (lower _) Parity.emptyBits z).card ≤ ceiling (k+1)
  · by_cases hm : Averaged.factorMean k z = 0
    · simp [spectrum,Averaged.applyMean,hm]
    · simp [hs,nonzero _ hm]
  · simp [spectrum,Averaged.applyMean,upper D z (lt_of_not_ge hs)]

theorem approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (band (D k))|) := by
  have h := Combined.approximation hl D hd (fun _ ↦ lower _) (fun _ ↦ Parity.emptyBits)
    (fun _ ↦ Parity.emptyBits)
  have hn : negligible (fun k ↦ ENNReal.ofReal
      ((1 + ((k+1 : ℕ) : ℝ)^8) * (((2*(k+1)+1 : ℕ) : ℝ)^2 * budget k))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul small
      ((1+(Polynomial.X+1)^8) * (2*(Polynomial.X+1)+1)^2))
    intro k
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,
      Polynomial.eval_X,Polynomial.eval_ofNat]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    push_cast
    rw [mul_assoc]
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h hn)
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  apply ENNReal.ofReal_le_ofReal
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← identity,← band_eq,subtract]
  exact stable _ _ _ (by omega) (by unfold budget; positivity) (difference hk (D k))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active

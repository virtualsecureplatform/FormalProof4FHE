import FormalProof4FHE.LWE.GSWOneCircularWeightedChangesPower

/-! # Geometric bounds at all multiples of the logarithm -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.WeightedChanges
open Filter
open RareShift (step diff Fixed chance touch)
open LocalChanges (Bound)

open scoped Topology
open PairMass (rounds)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

section

variable {f ε : ℕ → ℝ} {R C : ℝ}

theorem amplify (h : negligible (fun i ↦ ENNReal.ofReal (ε i))) (a : ℕ) :
    negligible (fun i ↦ ENNReal.ofReal (2^(a * rounds i) * ε i)) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    simpa only [Nat.succ_mul,add_comm (a * _),pow_add,mul_assoc] using PairMass.repetitions ih

theorem decay (hR : 1 < R) (b : ℕ) :
    ∃ a : ℕ, ∀ i : ℕ, 0 < i → (i:ℝ)^b * R⁻¹^(a * rounds i) ≤ (i:ℝ)⁻¹ := by
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt ((2:ℝ)^(b+1)) hR
  refine ⟨a,fun i hi ↦ ?_⟩
  have he : (i:ℝ) ≤ 2^rounds i := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) i).le
  have hr : 0 < R := by linarith
  rw [inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_succ,pow_mul]
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← pow_mul,mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity) ha.le _

theorem geometric (hR : 1 < R) (hC : 0 ≤ C) (h : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (hf : ∀ i, 0 ≤ f i)
    (he : ∀ᶠ i in atTop, ∀ t : ℕ, f i ≤ 2^t * ε i + C * R⁻¹^t) :
    negligible (fun i ↦ ENNReal.ofReal (f i)) := by
  rw [negligible_ofReal_iff hf]
  intro b
  obtain ⟨a,ha⟩ := decay hR b
  have hn : negligible (fun i ↦ ENNReal.ofReal (max (ε i) 0)) := by simpa using h
  have hε := (negligible_ofReal_iff (fun i ↦ mul_nonneg (by positivity)
    (le_max_right (ε i) 0))).mp (amplify hn a) b
  have ht : Tendsto (fun i : ℕ ↦ (i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hz := hε.add (ht.const_mul C)
  rw [mul_zero,add_zero] at hz
  refine squeeze_zero' (Eventually.of_forall fun i ↦ mul_nonneg (by positivity) (hf _)) ?_ hz
  filter_upwards [he,eventually_ge_atTop 1] with i hi hi'
  refine (mul_le_mul_of_nonneg_left (hi (a * rounds i)) (by positivity)).trans ?_
  rw [mul_add,mul_left_comm ((i:ℝ)^b) C]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left (ha i hi') hC)

theorem polynomial (hR : 1 < R) (hC : 0 ≤ C) (P : Polynomial ℕ)
    (h : negligible (fun i ↦ ENNReal.ofReal (ε i))) (hf : ∀ i, 0 ≤ f i)
    (he : ∀ᶠ i in atTop, ∀ t : ℕ, f i ≤ 2^t * ε i + P.eval i * C * R⁻¹^t) :
    negligible (fun i ↦ ENNReal.ofReal (f i)) := by
  let p : ℕ → ℝ := fun i ↦ ↑((P+1).eval i)
  have hp (i : ℕ) : p i = (↑(P.eval i):ℝ) + 1 := by simp [p]
  have hl (i : ℕ) : 1 ≤ p i := by rw [hp]; simp
  have hpos (i : ℕ) : 0 < p i := zero_lt_one.trans_le (hl i)
  have hn : negligible (fun i ↦ ENNReal.ofReal (max (ε i) 0)) := by simpa using h
  have hr : 0 < R := by linarith
  have hs : negligible (fun i ↦ ENNReal.ofReal (f i / p i)) := by
    refine geometric hR hC hn (fun i ↦ div_nonneg (hf _) (hpos _).le) ?_
    filter_upwards [he] with i hi
    intro t
    rw [div_le_iff₀ (hpos _),add_mul]
    refine (hi t).trans (add_le_add ?_ ?_)
    · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (hl i))
      gcongr
      exact le_max_left _ _
    rw [mul_comm _ (p i),← mul_assoc]
    have : (↑(P.eval i):ℝ) ≤ p i := by rw [hp]; simp
    gcongr
  refine negligible_of_le ?_ (scaled (P+1) hs)
  intro i
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (mul_div_cancel₀ (f i) (hpos i).ne').symm

theorem parameter {q : ℝ} (hq : q < 1/2) : ∃ R : ℝ, 1 < R ∧ 2*q*R < 1 := by
  by_cases hp : 0 < q
  · have ht : 0 < 2*q := by positivity
    have hu : 1 < 1/(2*q) := by rw [lt_div_iff₀ ht]; linarith
    obtain ⟨r,hr,he⟩ := exists_between hu
    exact ⟨r,hr,by rw [mul_comm]; exact (lt_div_iff₀ ht).mp he⟩
  exact ⟨2,by norm_num,by linarith⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.WeightedChanges

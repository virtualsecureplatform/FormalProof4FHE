import FormalProof4FHE.LWE.GSWOneCircularSwitchPairs

/-! # Limits of face averages for the tagged reduction -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Pairs.LocalLimit
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction Ball Ball.Many

variable {n h m d : ℕ} (C : Family n h m)

include C in
theorem capacity_bound : m * 2^h ≤ n := by
  let f : Fin m × Bits h → Fin n := fun p ↦ C.slot p.1 p.2
  have hf : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    change C.slot i a = C.slot j b at he
    have hi := congrArg (C.tag i) he
    simp only [C.mark,decide_true] at hi
    have ha := congrArg C.label he
    simp only [C.same] at ha
    simp_all
  simpa [Bits,Fintype.card_fun] using Fintype.card_le_of_injective f hf

def offsets := Finset.univ.image (fun p : Fin m × Bits h ↦ offsetAt C p.1 p.2)

noncomputable def test (_s x : Bits n) : ℝ := if x ∈ offsets C then 1 else 0

theorem unit_bound (s x : Bits n) : |test C s x| ≤ 1 := by
  unfold test
  split <;> simp

theorem faces (s : Bits n) : smallOn d (n * (1/2:ℝ)^d) (test C s) := by
  intro e c
  let f := fun x : Bits d ↦ join e Bool (x,c)
  let S := Finset.univ.filter (fun x ↦ f x ∈ offsets C)
  have hs : S.card ≤ (offsets C).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    intro x _ y _ he
    exact congrArg Prod.fst ((join e Bool).injective he)
  have ho : (offsets C).card ≤ m * 2^h := by
    unfold offsets
    refine Finset.card_image_le.trans ?_
    simp [Bits]
  have ha : (S.card : ℝ) ≤ n := by exact_mod_cast hs.trans (ho.trans (capacity_bound C))
  have he (x : Bits d) : |test C s (join e Bool (x,c))| =
      if f x ∈ offsets C then (1:ℝ) else 0 := by simp [test,f,abs_ite]
  simp_rw [he]
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  change (S.card : ℝ) / _ ≤ _
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat,div_pow,one_pow,← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right ha (by positivity)

variable [NeZero m]

theorem sampled : plain C (test C) Parity.emptyBits = 1 := by
  have he (s : Bits n) (i : Fin m) (u : Bits h) :
      moved (test C s) (offsetAt C i u) Parity.emptyBits = 1 := by
    have hx : Parity.combine (offsetAt C i u) Parity.emptyBits = offsetAt C i u := by
      funext j; simp [Parity.combine,Parity.emptyBits]
    rw [moved,hx,test,ite_eq_left]
    exact Finset.mem_image.mpr ⟨(i,u),Finset.mem_univ _,rfl⟩
  simp only [plain,he,Finset.expect_const Finset.univ_nonempty]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

noncomputable def rate (k : ℕ) : ℝ := dimension k * (1/2:ℝ)^cubic k

theorem rate_decay : negligible (fun k ↦ ENNReal.ofReal (rate k)) := by
  have hsmall : negligible (fun k ↦ ENNReal.ofReal ((1/2)^cubic k)) := by
    refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
    intro k
    have hc : k ≤ cubic k := (Nat.le_succ k).trans (Nat.le_self_pow (by decide) _)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
  refine negligible_of_le ?_ (negligible_polynomial_mul hsmall Flip.Original.size)
  intro k
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),Flip.Original.size_eq]
  exact le_rfl

theorem eventually_small {a : ℕ → ℝ}
    (ha : negligible (fun k ↦ ENNReal.ofReal (a k))) :
    ∀ᶠ k in Filter.atTop, a k ≤ 1/8 := by
  have hz := ha 0
  simp only [pow_zero,one_mul] at hz
  filter_upwards [hz.eventually (gt_mem_nhds
    (show (0:ℝ≥0∞) < ENNReal.ofReal (1/8) by positivity))] with k hk
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1/8)).mp hk.le

/-- Uniform in the family and in all lists up to the chosen length.
The response here is abstract and need not arise from a ciphertext observer. -/
theorem survives (l : ℕ) :
    ∀ᶠ k in Filter.atTop, ∀ {r j : ℕ} [NeZero j] (L : Family (dimension k) r j)
      (Y : Bits (dimension k) → List (Bits (dimension k))),
      (∀ s, (Y s).length ≤ l) →
      let A := spectrum L (test L) Y (k+1)
      (∑ z, (A z)^2) ≤ 4 * (rate k + error (k+1) (cubic k) l (rate k)) ∧
      1/2 ≤ band (k+1) A ∧ 1/8 ≤ retainedSum (k+1) A := by
  have hδ := decay rate_decay l
  have hε := four (decay (negligible_ofReal_add rate_decay hδ) 2)
  filter_upwards [Filter.eventually_ge_atTop 1,eventually_small hδ,eventually_small hε,
    eventually_small (four (negligible_ofReal_add rate_decay hδ))] with k hk hd he hmass
  intro r j inst L Y hy A
  have hb : 0 ≤ rate k := by unfold rate; positivity
  have hu := Pairs.uniform L (test L) Y (t := k+1) (by omega) (full_span k)
    hb (unit_bound L) (faces L) hy Parity.emptyBits
  rw [sampled] at hu
  obtain ⟨hm,hw⟩ := estimates L (test L) Y (t := k+1) (by omega) (full_span k)
    hb (unit_bound L) (faces L) hy (hd.trans (by norm_num))
  refine ⟨hm,?_⟩
  have hx : 7/8 ≤ synth A Parity.emptyBits := by
    unfold A
    linarith [(abs_le.mp hu).2]
  have hz : (synth A Parity.emptyBits)^2 - band (k+1) A ≤ 1/8 :=
    (abs_le.mp hw).2.trans he
  have hband : 1/2 ≤ band (k+1) A := by nlinarith
  refine ⟨hband,?_⟩
  have hs : Real.sqrt (∑ z, (A z)^2) ≤ 3/8 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num,(hm.trans hmass).trans (by norm_num)⟩
  linarith [(abs_le.mp ((discard (t := k+1) A).trans hs)).2]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Pairs.LocalLimit

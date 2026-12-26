import FormalProof4FHE.LWE.GSWOneCircularSketchHigh
import FormalProof4FHE.LWE.GSWOneCircularMaskOrthogonal

/-! # Keeping fresh error entropy in the body interaction bound -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Sketch.Noisy
open GSWSampling GSWSelfKey Security Interaction Internal.Shuffle
  RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {q n m : ℕ} [NeZero q] {G : Type} [Fintype G] [AddCommGroup G]
  (L : Vec q m →+ G) (p : G → ℝ) (F : Bits n → Vec q m)
local notation "Mat" => Mask q n m

noncomputable def density (x : G) (y : Vec q m) := p (x - L y)

omit [NeZero q] in
theorem diagonal {B : ℝ} (hp : ∀ x, p x ∈ Set.Icc (0:ℝ) B) (ht : ∑ x, p x ≤ 1)
    (s : Bits n) (A : Mat) :
    (∑ x, (GSWOneCircular.Mask.contrast F (density L p x) s A)^2) ≤ 2*B := by
  have hs (y : Vec q m) : (∑ x, density L p x y) ≤ 1 :=
    (Fintype.sum_equiv (Equiv.subRight (L y)) _ p (fun _ ↦ rfl)).le.trans ht
  let y := vecMul (binaryEmbed s) A
  have hb : 0 ≤ B := (hp 0).1.trans (hp 0).2
  refine le_trans (b := ∑ x, B * (density L p x (y + F s) + density L p x y))
    (Finset.sum_le_sum fun x _ ↦ ?_) ?_
  · have hu : density L p x (y + F s) ∈ Set.Icc (0:ℝ) B := hp _
    have hv : density L p x y ∈ Set.Icc (0:ℝ) B := hp _
    change (density L p x (y + F s) - density L p x y)^2 ≤ _
    nlinarith [hu.1,hu.2,hv.1,hv.2]
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  nlinarith [hs (y + F s),hs y]

theorem integrated {B : ℝ} (hp : ∀ x, p x ∈ Set.Icc (0:ℝ) B) (ht : ∑ x, p x ≤ 1) :
    (𝔼 A : Mat, ∑ x, (GSWOneCircular.Mask.offsetMean F (density L p x) A)^2) ≤
      2*B / (2:ℝ)^n := by
  rw [Finset.expect_sum_comm]
  simp_rw [GSWOneCircular.Mask.energy]
  rw [← Finset.sum_div,← Finset.expect_sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_le Finset.univ_nonempty fun A _ ↦ diagonal L p F hp ht s A

variable (χ : ProbComp (ZMod q)) (K : Mask q n m → G → ProbComp Bool)

def test (x : BatchTranscript (ZMod q) n m) := K x.1 (L x.2)

def Law : Prop := ∀ f : G → ℝ,
  (∑ e, Pr[= e | ProbComp.sampleIID m χ].toReal * f (L e)) = ∑ x, p x * f x

theorem formula (h : Law L p χ) :
    score (raw χ F) (test L K) =
      𝔼 A : Mat, ∑ x, (𝔼 s, density L p x (vecMul (binaryEmbed s) A + F s)) *
        accept (K A x) := by
  unfold score accept raw
  simp only [bind_assoc,pure_bind]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp_rw [Finset.expect_mul]
  rw [← Finset.expect_sum_comm,BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let y := vecMul (binaryEmbed s) A + F s
  rw [probOutput_bind_eq_sum_fintype,ENNReal.toReal_sum (fun _ _ ↦
    ENNReal.mul_ne_top probOutput_ne_top probOutput_ne_top)]
  simp only [ENNReal.toReal_mul,test,map_add]
  have he := h (fun x ↦ accept (K A (L y + x)))
  simp only [y,map_add,accept] at he
  refine he.trans ?_
  refine Fintype.sum_equiv (Equiv.addLeft (L y)) _ _ fun x ↦ ?_
  simp [density,y,add_assoc]

theorem gap_formula (h : Law L p χ) :
    score (raw χ F) (test L K) - score (raw χ 0) (test L K) =
      𝔼 A : Mat, ∑ x, GSWOneCircular.Mask.offsetMean F (density L p x) A *
        accept (K A x) := by
  rw [formula _ _ _ _ _ h,formula _ _ _ _ _ h]
  simp only [GSWOneCircular.Mask.offsetMean,GSWOneCircular.Mask.contrast,
    Finset.expect_sub_distrib,sub_mul,Finset.sum_sub_distrib,Pi.zero_apply,add_zero]

theorem bound {B : ℝ} (hp : ∀ x, p x ∈ Set.Icc (0:ℝ) B) (ht : ∑ x, p x ≤ 1)
    (h : Law L p χ) :
    |score (raw χ F) (test L K) - score (raw χ 0) (test L K)| ≤
      Real.sqrt ((Fintype.card G:ℝ) * (2*B / (2:ℝ)^n)) := by
  rw [gap_formula _ _ _ _ _ h]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  refine (Tangent.mean_square _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integrated L p F hp ht) (Nat.cast_nonneg _))
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun A _ ↦ ?_
  rw [mul_comm]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  refine (Finset.sum_le_sum (g := fun _ ↦ (1:ℝ)) fun x _ ↦ ?_).trans_eq (by simp)
  have hl : 0 ≤ accept (K A x) := ENNReal.toReal_nonneg
  have hu : accept (K A x) ≤ (1:ℝ≥0∞).toReal :=
    ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  rw [ENNReal.toReal_one] at hu
  nlinarith

noncomputable def mass {ι : Type} [Fintype ι] (x : ι → ZMod q) :=
  ∏ i, Pr[= x i | χ].toReal

theorem normalized {ι : Type} [Fintype ι] [DecidableEq ι] (hχ : Pr[⊥ | χ] = 0) :
    ∑ x : ι → ZMod q, mass χ x = 1 := by
  classical
  have h : ∑ x, Pr[= x | χ].toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ ↦ probOutput_ne_top),
      sum_probOutput_eq_one hχ,ENNReal.toReal_one]
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : ι) (x : ZMod q) ↦ Pr[= x | χ].toReal)]
  simp [h]

theorem marginal (S : Groups m) (hχ : Pr[⊥ | χ] = 0) : Law (restrict S) (mass χ) χ := by
  intro f
  let e := Equiv.piEquivPiSubtypeProd (fun i ↦ i ∈ S) (fun _ ↦ ZMod q)
  refine Eq.trans (b := ∑ z : (↥S → ZMod q) × ({i // i ∉ S} → ZMod q),
    mass χ z.1 * mass χ z.2 * f z.1) ?_ ?_
  · refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    simp only [ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn,ENNReal.toReal_prod]
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i ↦ i ∈ S)]
    dsimp [mass,e,Equiv.piEquivPiSubtypeProd,restrict]
    congr 3
    ext; simp
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [← Finset.sum_mul,← Finset.mul_sum,normalized χ hχ,mul_one]

theorem subset_bound (S : Groups m) (hχ : Pr[⊥ | χ] = 0)
    {b : ℝ} (hb : ∀ x, Pr[= x | χ].toReal ≤ b)
    (D : BatchTranscript (ZMod q) n m → ProbComp Bool) (base : Mask q n m → Vec q m) :
    |gap χ F D base S| ≤
      Real.sqrt (2 * ((q:ℝ)*b)^S.card / (2:ℝ)^n) := by
  have hp (x : ↥S → ZMod q) : mass χ x ∈ Set.Icc (0:ℝ) (b^S.card) := by
    refine ⟨Finset.prod_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg),?_⟩
    refine (Finset.prod_le_prod₀ (g := fun _ ↦ b) (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun _ _ ↦ hb _)).trans_eq ?_
    simp
  have ht := bound (restrict S) (mass χ) F χ (fun A x ↦ D (A,fill S (base A) x))
    hp (normalized χ hχ).le (marginal χ S hχ)
  simp only [Fintype.card_fun,Fintype.card_coe,ZMod.card,Nat.cast_pow] at ht
  refine ht.trans_eq (congrArg Real.sqrt ?_)
  rw [mul_pow]
  ring

theorem draw_bound (q R : ℕ) [NeZero q] (h : 2*R+1 ≤ q) (x : ZMod q) :
    Pr[= x | UniformInterval.draw q R].toReal ≤ 1 / (2*(R:ℝ)+1) := by
  have hi : Function.Injective (UniformInterval.value q R) := by
    intro a b hab
    have he := congrArg ZMod.val (sub_left_inj.mp hab)
    rw [ZMod.val_natCast_of_lt (a.isLt.trans_le h),ZMod.val_natCast_of_lt
      (b.isLt.trans_le h)] at he
    exact Fin.ext he
  rw [UniformInterval.draw,map_eq_bind_pure_comp,probOutput_bind_eq_sum_fintype]
  by_cases hx : ∃ i, UniformInterval.value q R i = x
  · obtain ⟨i,rfl⟩ := hx
    rw [Finset.sum_eq_single i]
    · simp only [Function.comp_apply,probOutput_pure,ite_true,mul_one,probOutput_uniformSample,
        Fintype.card_fin,ENNReal.toReal_inv,ENNReal.toReal_natCast]
      simp [one_div]
    · intro t _ hn
      simp [probOutput_pure,Ne.symm (hi.ne hn)]
    · simp
  push Not at hx
  simp [probOutput_pure,fun i ↦ Ne.symm (hx i)]
  positivity

theorem fresh_point (k : ℕ) (hk : 1 ≤ k) (x : ZMod (modulus k)) :
    Pr[= x | fresh k].toReal ≤ (2:ℝ)^scale k / modulus k := by
  have hs : 4 ≤ 2^scale k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ scale k by unfold scale; omega)
  have hr : 0 < wideRadius k := by unfold wideRadius weight radius; positivity
  have hq : 2*wideRadius k+1 ≤ modulus k := by
    rw [← radius_eq k hk]
    nlinarith
  have ha : |Pr[= x | fresh k].toReal -
      Pr[= x | UniformInterval.draw (modulus k) (wideRadius k)].toReal| ≤
      (1/2:ℝ)^retries k :=
    (abs_prEvent_toReal_sub_le_measureTVDist (fresh k)
      (UniformInterval.draw (modulus k) (wideRadius k)) (· = x) Measurable.of_discrete).trans
      (UniformInterval.sample_tvDist_le _ _ _)
  refine (sub_le_iff_le_add.mp ((le_abs_self _).trans ha)).trans ?_
  refine (add_le_add le_rfl (draw_bound _ _ hq x)).trans ?_
  have he : (1/2:ℝ)^retries k = 1 / modulus k := by
    simp [modulus,retries]
  rw [he]
  have hm : (2:ℝ)^scale k * wideRadius k = modulus k := by exact_mod_cast radius_eq k hk
  have hh : (4:ℝ) ≤ 2^scale k := by exact_mod_cast hs
  have hp : (0:ℝ) < wideRadius k := by exact_mod_cast hr
  have hn : (0:ℝ) < modulus k := by exact_mod_cast NeZero.pos _
  field_simp
  nlinarith

theorem fresh_gap {k : ℕ} (hk : 1 ≤ k) (S : Groups m)
    (f : Bits n → Vec (modulus k) m)
    (D : BatchTranscript (ZMod (modulus k)) n m → ProbComp Bool)
    (base : Mask (modulus k) n m → Vec (modulus k) m) :
    |gap (fresh k) f D base S| ≤ Real.sqrt (2 * ((2:ℝ)^scale k)^S.card / (2:ℝ)^n) := by
  have h := subset_bound f (fresh k) S (UniformInterval.sample_total _ _ _)
    (fresh_point k hk) D base
  rwa [mul_div_cancel₀ _ (show (modulus k:ℝ) ≠ 0 by exact_mod_cast NeZero.ne (modulus k))] at h

def depth (k : ℕ) := scale k ^ 4

theorem room (k : ℕ) :
    k * depth k + (scale k * depth k + 1) + k * 2 ≤ dimension k := by
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have hd : (k+1)^2 ≤ depth k :=
    Nat.pow_le_pow_right (by omega : 0 < k+1) (by decide : 2 ≤ 4)
  rw [hn,pow_succ,← show depth k = scale k ^ 4 from rfl]
  unfold scale
  nlinarith

theorem margin (k N : ℕ) (h : N^2 ≤ 2^k) :
    (N:ℝ)^depth k * Real.sqrt (2 * ((2:ℝ)^scale k)^depth k / (2:ℝ)^dimension k)
      ≤ (1/2:ℝ)^k := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,mul_comm (depth k) 2,pow_mul]
  have hn : ((N:ℝ)^2)^depth k ≤ 2^(k * depth k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
  rw [← pow_mul,← pow_succ',← mul_div_assoc,← pow_add,← pow_mul,div_pow,one_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [← pow_add,one_mul]
  exact pow_le_pow_right₀ (by norm_num) (room k)

variable (D : ∀ k, ViewObserver k)
  (base : ∀ k, Mask (modulus k) (dimension k) (count k) → Vec (modulus k) (count k))

theorem low_mass : ∀ᶠ k in Filter.atTop,
    ∑ S ∈ small (count k) (depth k), |coeff (response fresh D base k) S| ≤ (1/2:ℝ)^k := by
  filter_upwards [eventually_polynomial_lt (((rowPolynomial+1)*2)^2),Filter.eventually_ge_atTop 1]
    with k h hk
  simp only [Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_ofNat,rowPolynomial_eval] at h
  have he := margin k _ h.le
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at he
  refine le_trans (low_of_bound _ _ _ _ _ (Real.sqrt_nonneg _) ?_) he
  intro S hs
  refine (fresh_gap hk S _ _ _).trans (Real.sqrt_le_sqrt ?_)
  gcongr
  exact one_le_pow₀ (by norm_num)

noncomputable def remainder (k : ℕ) :=
  ∑ S ∈ Finset.univ \ small (count k) (depth k), coeff (response fresh D base k) S

theorem difference : negligible (fun k ↦ ENNReal.ofReal
    |full fresh D k - (|remainder D base k|)|) := by
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [low_mass D base] with k h
  apply ENNReal.ofReal_le_ofReal
  rw [full,raw_advantage]
  exact (abs_abs_sub_abs_le _ _).trans (split_of_bound _ _ _ _ _ h)

theorem circular_iff :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remainder D base k|) := by
  have h := difference D base
  change negligible (fun k ↦ ENNReal.ofReal (full fresh D k)) ↔ _
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add h ht)
    intro k
    exact ENNReal.ofReal_le_ofReal
      (sub_le_iff_le_add.mp ((le_abs_self _).trans (abs_sub_comm _ _).le))
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add h ht)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))

theorem coordinates {d : ℕ → ℕ} {C : ℕ → Type} [∀ k, Fintype (C k)]
    (coins : ∀ k, ProbComp (C k))
    (T : ∀ k, Mask (modulus k) (dimension k) (count k) → C k →
      Tree (Fin (count k)) (ZMod (modulus k)) (d k))
    (hd : ∀ᶠ k in Filter.atTop, d k ≤ depth k)
    (h : ∀ᶠ k in Filter.atTop, adaptive (native k) (publicSamples k) (D k)
      (coordinate k) (coins k) (T k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [hd,h,eventually_polynomial_lt ((rowPolynomial+1)^2),
    Filter.eventually_ge_atTop 1] with k hd' ht hm hk
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,rowPolynomial_eval] at hm
  apply ENNReal.ofReal_le_ofReal
  let K := fun (u : Fin (d k) → Fin (count k))
      (x : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) ↦
    coins k >>= fun c ↦ Tree.replay (T k x.1 c) u (x.2 ∘ u)
  let R := liftObserver (native k) (dimension k) (publicSamples k) (D k)
  have he (X) := linear X R (fun _ ↦ (1:ℝ)) K (fun x ↦ (ht x.1 x.2).trans (by
    simp only [one_mul]
    exact Tree.random_replay x.2 (coins k) (T k x.1)))
  rw [raw_advantage,he,he,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (margin k _ hm.le)
  refine (Finset.sum_le_sum (g := fun _ ↦
    Real.sqrt (2 * ((2:ℝ)^scale k)^depth k / (2:ℝ)^dimension k)) fun u _ ↦ ?_).trans ?_
  · let S := Finset.univ.image u
    have hs : S.card ≤ depth k :=
      Finset.card_image_le.trans (by simpa using hd')
    have hp : partialTest (K u) (fun _ ↦ 0) S = K u := by
      funext x
      have ha : fill S 0 (restrict S x.2) ∘ u = x.2 ∘ u := by
        funext i
        simp [fill,restrict,S]
      simp only [partialTest,K,ha]
    have hb := fresh_gap hk S (signal (n := dimension k) (native k) (publicSamples k))
      (K u) (fun _ ↦ 0)
    rw [gap,hp] at hb
    simp only [one_mul]
    exact hb.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hs) (by norm_num)) (by positivity)))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith :
    (Security.count k:ℝ) ≤ (Security.count k:ℝ) + 1) _).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Security.count k)]) hd')) (Real.sqrt_nonneg _)

end FormalProof4FHE.LWE.GSWOneCircular.Sketch.Noisy

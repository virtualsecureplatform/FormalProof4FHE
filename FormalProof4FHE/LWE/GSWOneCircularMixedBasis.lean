import FormalProof4FHE.LWE.GSWOneCircularTensorLeading
import FormalProof4FHE.LWE.GSWOneCircularTriangleFamily

/-! # Public changes of basis for the quadratic part of the GSW reduction -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.MixedBasis
open GSWSelfKey Recycle Reduction TFHE.NoiseBounds GSWSampling

variable {n q : ℕ} [NeZero q]
local notation "N" => n.choose 2
abbrev Basis (q n : ℕ) := (Matrix (Index n) (Index n) (ZMod q))ˣ

variable (U : Basis q n)

def rotate (X : BatchTranscript (ZMod q) n N) : BatchTranscript (ZMod q) n N :=
  (X.1 * U.val, X.2 ᵥ* U.val)

def masks (A : Table (Vec q n) N) := rows.symm (rows A * U.val)

omit [NeZero q] in
theorem undo (X : BatchTranscript (ZMod q) n N) : rotate U⁻¹ (rotate U X) = X := by
  simp [rotate, Matrix.mul_assoc, vecMul_vecMul]

omit [NeZero q] in
theorem bijective : Function.Bijective (rotate U) :=
  Function.bijective_iff_has_inverse.mpr ⟨rotate U⁻¹, undo U, by
    intro X
    simpa using undo U⁻¹ X⟩

omit [NeZero q] in
theorem masks_undo (A : Table (Vec q n) N) : masks U⁻¹ (masks U A) = A := by
  simp [masks, Matrix.mul_assoc]

omit [NeZero q] in
theorem masks_bijective : Function.Bijective (masks U) :=
  Function.bijective_iff_has_inverse.mpr ⟨masks U⁻¹, masks_undo U, by
    intro A
    simpa using masks_undo U⁻¹ A⟩

variable (a : ℕ)

omit [NeZero q] in
theorem decode (s : Fin n → Bool) (A : Table (Vec q n) N) (e : Vec q N) :
    rotate U⁻¹ (encode (binaryEmbed s) A (e + signal a s ᵥ* U.val)) =
      encode (binaryEmbed s) (masks U⁻¹ A) (e ᵥ* (U⁻¹).val + signal a s) := by
  simp [rotate, encode, batch, masks, add_vecMul, vecMul_vecMul]

def Short (E T : ℕ) : Prop :=
  ∀ j, E * (∑ i, (LatticeCrypto.centeredRepr ((U⁻¹).val i j)).natAbs) ≤ T

theorem short {E T : ℕ} (h : Short U E T) (e : Vec q N)
    (he : ∀ i, (LatticeCrypto.centeredRepr (e i)).natAbs ≤ E) (j : Index n) :
    (LatticeCrypto.centeredRepr ((e ᵥ* (U⁻¹).val) j)).natAbs ≤ T := by
  refine le_trans ?_ (h j)
  rw [Finset.mul_sum]
  unfold vecMul dotProduct
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  exact (centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul_right _ (he i))

variable (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (R rounds : ℕ)
local notation "M" => errorCount g n p
local notation "C" => Product.compiler g p a read
local notation "Wide" => UniformInterval.sample q R rounds

def mixed := do
  let s ← $ᵗ (Fin n → Bool)
  let e ← ProbComp.sampleIID N χ
  let A ← $ᵗ Table (Vec q n) N
  pure (encode (binaryEmbed s) A (e + signal a s ᵥ* U.val))

def prepare (X : BatchTranscript (ZMod q) n N) :=
  generate C R rounds (rotate U⁻¹ X)

theorem distance (T E : ℕ) (hb : g.base = 2)
    (hs : ∀ d : Fin g.levels, 2 ^ (d.val - a) * T ≤ 2 ^ a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) (he : Short U E T) :
    tvDist (mixed U a χ >>= prepare U a g p R rounds)
      (($ᵗ (Fin n → Bool)) >>= fun s ↦ draw (target g n p) R rounds s 0) ≤
      loss M R rounds (N*(T+2^a) + 2^a) + cost N M (Fintype.card (Vec q n)) := by
  simp only [mixed, bind_assoc, pure_bind]
  apply tvDist_bind_left_le_const'
  intro s
  unfold tvDist
  conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID N χ) (by simp)]
  apply tvDist_bind_left_le_const
  intro e he'
  have hf (i : Index n) := hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
    _ _ e he' i)
  simp only [prepare, decode]
  have h := evalDist_bind_bijective_uniform_cross _ (masks_bijective U⁻¹)
    (fun A ↦ generate C R rounds (encode (binaryEmbed s) A
      (e ᵥ* (U⁻¹).val + signal a s)))
  unfold tvDist
  rw [h]
  have ht := short U he e hf
  exact real_le C (target g n p) R rounds s _ _ _ (small a s _ T ht)
    (compile_bound a g p T T hb hs le_rfl s _ ht)

variable (D : Observer g n p)

def test (X : BatchTranscript (ZMod q) n N) :=
  prepare U a g p R rounds X >>= liftObserver g n p D


variable (μ : ProbComp (Basis q n))

noncomputable def gap :=
  (μ >>= fun V ↦ mixed V a χ >>= test V a g p R rounds D).boolDistAdvantage
    (μ >>= fun V ↦ ($ᵗ BatchTranscript (ZMod q) n N) >>= test V a g p R rounds D)

theorem comparison (T E : ℕ) (hb : g.base = 2)
    (hs : ∀ d : Fin g.levels, 2 ^ (d.val - a) * T ≤ 2 ^ a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E)
    (he : ∀ V ∈ support μ, Short V E T) :
    |advantage g n p Wide D - gap a g p χ R rounds D μ| ≤
      (loss M R rounds (N*(T+2^a) + 2^a) + cost N M (Fintype.card (Vec q n))) +
      (cost N M (Fintype.card (Col q n)) +
        LearningWithErrors.realAdvantage (binary n M Wide) (liftObserver g n p D)) := by
  have hr₀ : tvDist (μ >>= fun V ↦ mixed V a χ >>= prepare V a g p R rounds)
      (($ᵗ (Fin n → Bool)) >>= fun s ↦ draw (target g n p) R rounds s 0) ≤
      loss M R rounds (N*(T+2^a) + 2^a) + cost N M (Fintype.card (Vec q n)) := by
    unfold tvDist
    conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      μ (by simp)]
    exact tvDist_bind_left_le_const _ _ _ _ fun V hv ↦
      distance V a g p χ R rounds T E hb hs hχ (he V hv)
  have hr := (tvDist_bind_right_le (liftObserver g n p D) _ _).trans hr₀
  rw [tvDist_comm] at hr
  have hu₀ : tvDist (μ >>= fun V ↦ ($ᵗ BatchTranscript (ZMod q) n N) >>=
      prepare V a g p R rounds)
      ($ᵗ BatchTranscript (ZMod q) n M) ≤ cost N M (Fintype.card (Col q n)) := by
    unfold tvDist
    conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      μ (by simp)]
    apply tvDist_bind_left_le_const'
    intro V
    unfold tvDist prepare
    rw [evalDist_bind_bijective_uniform_cross _ (bijective V⁻¹) (generate C R rounds)]
    exact uniform_le C R rounds
  have hu := (tvDist_bind_right_le (liftObserver g n p D) _ _).trans hu₀
  have h := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (normalized_draw g n p R rounds) D
  rw [← zero_advantage]
  refine (SingleScale.compare_five _ _ _ (ideal g n p >>= D) _).trans
    (add_le_add ?_ (add_le_add ?_ le_rfl))
  · unfold ProbComp.boolDistAdvantage test
    rw [probOutput_congr rfl h]
    simp only [bind_assoc, pure_bind]
    simp only [bind_assoc] at hr
    exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans hr
  · unfold ProbComp.boolDistAdvantage test ideal
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    simp only [bind_assoc] at hu
    exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans hu

section Family
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

noncomputable def floodCost (k : ℕ) :=
  loss (count k) (wideRadius k) (retries k)
    (samples k * (tolerance k + weight k) + weight k)

theorem flood_negligible : negligible (fun k ↦ ENNReal.ofReal (floodCost k)) := by
  let P : Polynomial ℕ := 2 * (2 * (Polynomial.X + 1)^5)^2 + 1
  refine negligible_of_le ?_ (negligible_polynomial_mul native_overhead_negligible P)
  intro k
  have hp : P.eval k = 2 * dimension k ^ 2 + 1 := by
    simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  have hs : samples k ≤ dimension k ^ 2 := by
    unfold samples
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [hp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold floodCost overhead loss
  rw [mul_left_comm (↑(2 * dimension k ^ 2 + 1 : ℕ) : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  conv_rhs => rw [mul_add, ← mul_div_assoc]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Nat.cast_mul]
    apply Nat.cast_le.mpr
    rw [add_mul, one_mul]
    have ht : tolerance k ≤ weight k := by
      unfold tolerance weight
      exact Nat.pow_le_pow_right (by decide) (by omega)
    refine Nat.add_le_add ?_ (Nat.le_add_left _ _)
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul hs (by omega)
  · exact le_mul_of_one_le_left (by positivity) (by norm_cast; omega)

variable (O : ∀ k, ViewObserver k)
  (ν : ∀ k, ProbComp (Basis (modulus k) (dimension k)))

def Admissible : Prop :=
  ∀ᶠ k in Filter.atTop, ∀ V ∈ support (ν k), Short V (narrowPrecision k) (tolerance k)

noncomputable def tableGap (k : ℕ) :=
  gap (cutoff k) (native k) (publicSamples k) (narrow k) (wideRadius k) (retries k) (O k) (ν k)

theorem negligible_difference
    (hν : Admissible ν)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k))) :
    negligible (fun k ↦ ENNReal.ofReal |SingleScale.fullGap O k - tableGap O ν k|) := by
  have hv := hash_negligible (fun k ↦ Fintype.card (Vec (modulus k) (dimension k))) (by
    intro k
    simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.pow_le_pow_right (NeZero.pos _) (Nat.le_succ _))
  have hc := hash_negligible (fun k ↦ Fintype.card (Col (modulus k) (dimension k))) (by
    intro k
    simp only [Col, Vec, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, pow_succ, le_refl])
  have hw := Restriction.wide_negligible (r := dimension)
    (fun k ↦ liftObserver (native k) (dimension k) (publicSamples k) (O k)) hz
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add flood_negligible hv) (negligible_ofReal_add hc hw))
  filter_upwards [Filter.eventually_ge_atTop 7, show ∀ᶠ k in Filter.atTop, _ from hν] with k hk hvk
  exact ENNReal.ofReal_le_ofReal (comparison (cutoff k) (native k) (publicSamples k)
    (narrow k) (wideRadius k) (retries k) (O k) (ν k) (tolerance k) (narrowPrecision k)
    rfl (Product.scale_bound k (by omega)) (narrow_support_bound k)
    hvk)

theorem circular_iff_mixed
    (hν : Admissible ν)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (tableGap O ν k)) := by
  have h := negligible_difference O ν hν hz
  change negligible (fun k ↦ ENNReal.ofReal (SingleScale.fullGap O k)) ↔ _
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (SingleScale.fullGap O k - tableGap O ν k)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (SingleScale.fullGap O k - tableGap O ν k)])


def digitMod (k : ℕ) := 2^(2 * scale k)

instance (k : ℕ) : NeZero (digitMod k) := ⟨by unfold digitMod; positivity⟩

theorem even_digit (k : ℕ) : 2 ∣ digitMod k :=
  dvd_pow_self _ (by unfold scale; omega)

theorem even_full (k : ℕ) : 2 ∣ modulus k := by
  unfold modulus
  exact dvd_pow_self _ (by unfold scale; positivity)

abbrev SmallBasis (k : ℕ) := Basis (digitMod k) (dimension k)

def liftInverse {k : ℕ} (V : SmallBasis k) :=
  (V⁻¹).val.map (fun z ↦ (z.val : ZMod (modulus k)))

open Tensor.Frame.Leading in
theorem invertible {k : ℕ} (V : SmallBasis k) : IsUnit (liftInverse V) := by
  apply unit_of_parity (even_full k) (show modulus k = 2^(scale k ^ 2) by unfold modulus; rfl)
  have h : parity (even_full k) (samples k) (liftInverse V) =
      parity (even_digit k) (samples k) (V⁻¹).val := by
    ext i j
    change ZMod.castHom (even_full k) (ZMod 2) (((V⁻¹).val i j).val : ZMod (modulus k)) =
      ZMod.castHom (even_digit k) (ZMod 2) ((V⁻¹).val i j)
    rw [map_natCast, ← ZMod.natCast_zmod_val ((V⁻¹).val i j), map_natCast]
    simp
  unfold samples at h
  rw [h]
  exact (V⁻¹).isUnit.map _

noncomputable def expand {k : ℕ} (V : SmallBasis k) : Basis (modulus k) (dimension k) :=
  (invertible V).unit⁻¹

theorem reduce {k : ℕ} (V : SmallBasis k) (hd : digitMod k ∣ modulus k) :
    (ZMod.castHom hd (ZMod (digitMod k))).mapMatrix (expand V).val = V.val := by
  let f := (ZMod.castHom hd (ZMod (digitMod k))).mapMatrix (m := Index (dimension k))
  have h : f ((expand V)⁻¹).val = (V⁻¹).val := by
    rw [expand, inv_inv]
    ext i j
    change ZMod.castHom hd _ (((V⁻¹).val i j).val : ZMod (modulus k)) = _
    rw [map_natCast, ZMod.natCast_zmod_val]
  change f (expand V).val = _
  calc
    _ = f (expand V).val * ((V⁻¹).val * V.val) := by simp
    _ = _ := by rw [← Matrix.mul_assoc, ← h, ← map_mul]; simp

theorem room (k : ℕ) (hk : 22 ≤ k) :
    narrowPrecision k * (samples k * digitMod k) ≤ tolerance k := by
  have hs : samples k ≤ dimension k ^ 2 := by
    unfold samples
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have ht : 23 ≤ scale k := by unfold scale; omega
  have hp : scale k ≤ 2 ^ scale k := Nat.lt_two_pow_self.le
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left hp 4)
    (Nat.mul_le_mul_right _ (hs.trans (Nat.pow_le_pow_left
      (hn.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 5))) 2)))).trans ?_
  unfold digitMod tolerance
  rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by
    have : 23 * scale k ≤ scale k ^ 2 := by nlinarith
    omega)

theorem admissible (ρ : ∀ k, ProbComp (SmallBasis k)) :
    Admissible (fun k ↦ expand <$> ρ k) := by
  filter_upwards [Filter.eventually_ge_atTop 22] with k hk
  intro V hv
  rw [support_map] at hv
  obtain ⟨U,_,rfl⟩ := hv
  intro j
  refine le_trans (Nat.mul_le_mul_left _ ?_) (room k hk)
  rw [expand, inv_inv]
  calc
    _ ≤ ∑ _ : Index (dimension k), digitMod k := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact (centeredRepr_natCast_natAbs_le (q := modulus k)
        ((U⁻¹).val i j).val).trans (ZMod.val_lt _).le
    _ = _ := by simp [Index, samples]

theorem circular_iff_dense (ρ : ∀ k, ProbComp (SmallBasis k))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (tableGap O (fun i ↦ expand <$> ρ i) k)) :=
  circular_iff_mixed O _ (admissible ρ) hz

theorem digit_dvd (k : ℕ) (hk : 1 ≤ k) : digitMod k ∣ modulus k := by
  unfold digitMod modulus
  have : 2 ≤ scale k := by unfold scale; omega
  exact pow_dvd_pow _ (by nlinarith)

noncomputable def uniformBasis (k : ℕ) : ProbComp (SmallBasis k) := by
  classical
  letI : SampleableType (SmallBasis k) := SampleableType.ofFintype _
  exact $ᵗ SmallBasis k

noncomputable def uniformGap :=
  tableGap O (fun i ↦ expand <$> uniformBasis i)

theorem circular_iff_uniform
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (uniformGap O k)) :=
  circular_iff_dense O uniformBasis hz

end Family

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.MixedBasis

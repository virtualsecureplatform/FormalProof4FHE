import FormalProof4FHE.LWE.GSWOneCircularStoredParitySeparation
import FormalProof4FHE.LWE.GSWOneCircularSketchGame
import FormalProof4FHE.LWE.GSWOneCircularTensorDifference

/-! # Random projection of the public LWE witness equations -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LeftoverHash

theorem push {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    [SampleableType X] [SampleableType Y] (L : X →+ Y) (hl : Function.Surjective L)
    (F : Y → ProbComp Bool) :
    evalDist (($ᵗ X) >>= fun x ↦ F (L x)) = evalDist (($ᵗ Y) >>= F) := by
  have he (y : Y) : evalDist (($ᵗ X) >>= fun x ↦ F (L x + y)) =
      evalDist (($ᵗ X) >>= fun x ↦ F (L x)) := by
    obtain ⟨u,rfl⟩ := hl y
    simp_rw [← map_add]
    exact evalDist_bind_bijective_uniform_cross (Equiv.addRight u) (Equiv.addRight u).bijective
      (fun x ↦ F (L x))
  conv_lhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero ($ᵗ Y) (by simp)]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero ($ᵗ X) (by simp)]
  refine Eq.trans (b := evalDist (do
    let y ← $ᵗ Y
    let x ← $ᵗ X
    F (L x + y))) (evalDist_bind_congr' _ fun y ↦ (he y).symm) ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun x ↦ ?_
  exact evalDist_bind_bijective_uniform_cross (Equiv.addLeft (L x))
    (Equiv.addLeft (L x)).bijective F

section Generic
variable {q n m r d : ℕ} [NeZero q]
abbrev Vec (q n : ℕ) := Fin n → ZMod q
abbrev Seed (q r d : ℕ) := Fin r → Vec q d
abbrev Mat (q n m : ℕ) := Matrix (Fin n) (Fin m) (ZMod q)

def compress (ι : Fin r ↪ Fin m) (H : Seed q r d) : Vec q m →+ Vec q d where
  toFun v := (v ∘ ι) ᵥ* Matrix.of H
  map_zero' := zero_vecMul _
  map_add' _ _ := add_vecMul _ _ _

omit [NeZero q] in
theorem onto (ι : Fin r ↪ Fin m) (H : Seed q r d)
    (h : Tensor.Difference.coversAll H) : Function.Surjective (compress ι H) := by
  classical
  intro y
  obtain ⟨s,t,rfl⟩ := h y
  let V := fun a : Fin r → Bool ↦ Function.extend ι (binaryEmbed a : Vec q r) 0
  have hv (a : Fin r → Bool) : compress ι H (V a) = binarySubsetSum H a := by
    funext j
    simp [V,compress,vecMul,dotProduct,Function.Injective.extend_apply ι.injective,
      binaryEmbed,binarySubsetSum,Finset.sum_apply,ite_apply,ite_mul]
  exact ⟨V s - V t, by rw [map_sub,hv,hv]⟩

def compressRows (L : Vec q m →+ Vec q d) : Mat q n m →+ Mat q n d where
  toFun A := Matrix.of fun i ↦ L (A i)
  map_zero' := Matrix.ext fun _ j ↦ congrFun (map_zero L) j
  map_add' A B := Matrix.ext fun i j ↦ congrFun (map_add L (A i) (B i)) j

omit [NeZero q] in
theorem onto_rows (L : Vec q m →+ Vec q d) (hl : Function.Surjective L) :
    Function.Surjective (compressRows (n := n) L) := by
  intro A
  choose f hf using fun i ↦ hl (A i)
  exact ⟨Matrix.of f, Matrix.ext fun i j ↦ congrFun (hf i) j⟩

variable (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p

theorem ideal_post (χ : ProbComp (ZMod q)) (L : Vec q M →+ Vec q d)
    (hl : Function.Surjective L) (K : Mat q n d → Vec q d → ProbComp Bool) :
    evalDist (LeftoverHash.ideal >>= Sketch.post g p χ L (fun A ↦ K (compressRows L A))) =
      evalDist (do
        let A ← $ᵗ Mat q n d
        let b ← $ᵗ Vec q d
        K A b) := by
  rw [evalDist_bind,SeededProductTV.evalDist_ideal_eq_joint,← evalDist_bind]
  simp only [SeededProductTV.joint,bind_assoc,pure_bind,Sketch.post]
  refine Eq.trans ?_ (push _ (onto_rows L hl) (fun A ↦ ($ᵗ Vec q d) >>= K A))
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID M χ) (by simp)]
  refine evalDist_bind_congr' _ fun e ↦ ?_
  exact evalDist_bind_bijective_uniform_cross (Equiv.addRight (L e))
    (Equiv.addRight (L e)).bijective (K (compressRows L A))

open GSWMixedStoredView
def observe (L : Vec q M →+ Vec q d) (K : Mat q n d → Vec q d → ProbComp Bool)
    (v : StoredView g n p) :=
  let X := readView g (maskingView g v)
  K (compressRows L X.1) (L X.2)

theorem conditional (χ : ProbComp (ZMod q)) (L : Vec q M →+ Vec q d)
    (hl : Function.Surjective L) (K : Mat q n d → Vec q d → ProbComp Bool) :
    (real g n p χ >>= observe g p L K).boolDistAdvantage
      (do
        let A ← $ᵗ Mat q n d
        let b ← $ᵗ Vec q d
        K A b) ≤ Real.sqrt ((q:ℝ)^d / 2^n) / 2 := by
  have hd : Sketch.reads g p (observe g p L K) L (fun A ↦ K (compressRows L A)) := by
    intro A b
    simp only [observe,readView_storeTranscript]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (Sketch.real_law g p χ _ _ _ hd),
    ← probOutput_congr (rfl : true = true) (ideal_post g p χ L hl K)]
  refine (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le _ _ _).trans ?_)
  simpa only [Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using
    Sketch.distance L (Sketch.signal (n := n) g p) hl

end Generic
open Tangent.Clique.Direct.Reorder.Block.Fixed (expand total)

theorem average_bound {I : Type} [Fintype I] (P : ProbComp I)
    (F G : I → ProbComp Bool) (bad : I → Prop) [DecidablePred bad] {δ : ℝ}
    (hd : 0 ≤ δ) (h : ∀ i, ¬ bad i → (F i).boolDistAdvantage (G i) ≤ δ) :
    (P >>= F).boolDistAdvantage (P >>= G) ≤ δ + Pr[bad | P].toReal := by
  have hb (i : I) : |Sketch.accept (F i) - Sketch.accept (G i)| ≤ δ +
      (if bad i then (1:ℝ) else 0) := by
    split
    · have ht (A : ProbComp Bool) : Sketch.accept A ∈ Set.Icc (0:ℝ) 1 := by
        refine ⟨ENNReal.toReal_nonneg,?_⟩
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
      exact abs_le.mpr ⟨by linarith [(ht (F i)).1,(ht (G i)).2],
        by linarith [(ht (F i)).2,(ht (G i)).1]⟩
    · rw [add_zero]
      exact h i (by assumption)
  change |Extrapolate.score P F - Extrapolate.score P G| ≤ _
  rw [expand,expand,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ i, Pr[= i | P].toReal * (δ + if bad i then (1:ℝ) else 0))
    (Finset.sum_le_sum fun i _ ↦ ?_) ?_
  · rw [← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hb i) ENNReal.toReal_nonneg
  rw [probEvent_eq_sum_fintype_ite,ENNReal.toReal_sum]
  · simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,Tangent.Clique.Direct.Reorder.Block.Fixed.total P,one_mul]
    exact le_of_eq (congrArg (δ + ·) (Finset.sum_congr rfl fun i _ ↦ by split <;> simp))
  intro i _
  split <;> simp [probOutput_ne_top]

def depth (k : ℕ) := scale k ^ 2
abbrev HSeed (k : ℕ) := Seed (modulus k) (rows k) (depth k)
abbrev Reduced (k : ℕ) := Vec (modulus k) (depth k)
abbrev Block (k : ℕ) := Mat (modulus k) (dimension k) (depth k)
abbrev Columns (k : ℕ) := Coords k → Reduced k

def pack (k : ℕ) (H : HSeed k) (A : Block k) (b : Reduced k) : Columns k :=
  Sum.elim (fun _ ↦ b) (Sum.elim (fun i ↦ A i) H)

def matrix (k : ℕ) (H : HSeed k) (v : View k) : Columns k :=
  let X := GSWMixedStoredView.readView (native k) (maskingView (native k) v)
  let L := compress (index k) H
  pack k H (compressRows L X.1) (L X.2)

def projected (k : ℕ) : ProbComp (Columns k) := do
  let H ← $ᵗ HSeed k
  let v ← real (native k) (dimension k) (publicSamples k) (fresh k)
  return matrix k H v

def combine (k : ℕ) : HSeed k × (Block k × Reduced k) ≃ Columns k where
  toFun x := pack k x.1 x.2.1 x.2.2
  invFun f := (fun j ↦ f (.inr (.inr j)), Matrix.of fun i ↦ f (.inr (.inl i)), f (.inl ()))
  left_inv _ := rfl
  right_inv f := by
    funext i
    rcases i with _|(_|_) <;> rfl

theorem independent (k : ℕ) (D : Columns k → ProbComp Bool) :
    evalDist (do
      let H ← $ᵗ HSeed k
      let A ← $ᵗ Block k
      let b ← $ᵗ Reduced k
      D (pack k H A b)) = evalDist (($ᵗ Columns k) >>= D) := by
  rw [← evalDist_bind_bijective_uniform_cross (combine k) (combine k).bijective D,
    evalDist_bind ($ᵗ (HSeed k × (Block k × Reduced k))),
    ← FiniteProduct.evalDist_independent_uniform_product,← evalDist_bind]
  simp only [bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun H ↦ ?_
  rw [evalDist_bind ($ᵗ (Block k × Reduced k)),
    ← FiniteProduct.evalDist_independent_uniform_product,← evalDist_bind]
  simp only [bind_assoc,pure_bind]
  rfl

theorem finite (k : ℕ) (D : Columns k → ProbComp Bool) :
    (projected k >>= D).boolDistAdvantage (($ᵗ Columns k) >>= D) ≤
      Real.sqrt ((modulus k:ℝ)^depth k / 2^dimension k) / 2 +
      Real.sqrt ((modulus k:ℝ)^depth k / 2^rows k) := by
  classical
  let bad := fun H : HSeed k ↦ ¬ Tensor.Difference.coversAll H
  have hb : Pr[bad | $ᵗ HSeed k].toReal ≤ Real.sqrt ((modulus k:ℝ)^depth k / 2^rows k) := by
    simpa only [Reduced,Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using
      Tensor.Difference.failure bad (fun _ h hn ↦ hn h)
  unfold ProbComp.boolDistAdvantage
  rw [← probOutput_congr (rfl : true = true) (independent k D)]
  simp only [projected,bind_assoc,pure_bind]
  refine le_trans (average_bound _ _ _ bad (by positivity :
    0 ≤ Real.sqrt ((modulus k:ℝ)^depth k / 2^dimension k) / 2) ?_) (add_le_add le_rfl hb)
  intro H h
  exact conditional (native k) (publicSamples k) (fresh k) (compress (index k) H)
    (onto _ _ (not_not.mp h)) (fun A b ↦ D (pack k H A b))

theorem entropy (k : ℕ) (hk : 3 ≤ k) :
    scale k ^ 2 * depth k + 2*k ≤ dimension k ∧
    scale k ^ 2 * depth k + 2*k ≤ rows k := by
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  have hh : 2*k ≤ scale k ^ 4 := by
    have h : scale k ^ 2 ≤ scale k ^ 4 := Nat.pow_le_pow_right (by unfold scale; omega) (by decide)
    unfold scale at *
    nlinarith
  have hs : scale k ^ 2 * depth k + 2*k ≤ 2 * scale k ^ 4 := by
    unfold depth
    nlinarith
  constructor
  · rw [hn]
    exact hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold scale; omega) (by decide)))
  refine le_of_mul_le_mul_left ?_ (by omega : 0 < k-2)
  refine (Nat.mul_le_mul (show k-2 ≤ scale k by unfold scale; omega) hs).trans ?_
  have he := enough k hk
  rw [hn] at he
  nlinarith

theorem exponential (k n : ℕ) (h : scale k ^ 2 * depth k + 2*k ≤ n) :
    Real.sqrt ((modulus k:ℝ)^depth k / 2^n) ≤ (1/2:ℝ)^k := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow,one_pow,div_pow,one_pow,← pow_mul,Nat.mul_comm k 2]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  have hm : modulus k ^ depth k * 2^(2*k) ≤ 2^n := by
    unfold modulus
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) h
  exact_mod_cast hm

theorem uniform (D : ∀ k, Columns k → ProbComp Bool) :
    negligible (fun k ↦ ENNReal.ofReal
      ((projected k >>= D k).boolDistAdvantage (($ᵗ Columns k) >>= D k))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    DiscreteGaussianTail.half_pow_negligible DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 3] with k hk
  apply ENNReal.ofReal_le_ofReal
  exact (finite k (D k)).trans (add_le_add
    ((div_le_self (Real.sqrt_nonneg _) (by norm_num)).trans (exponential k _ (entropy k hk).1))
    (exponential k _ (entropy k hk).2))

open GSWMixedStoredView

def raw (k : ℕ) (v : View k) := readView (native k) (maskingView (native k) v)

def asMatrix (k : ℕ) (C : Columns k) : Matrix (Fin (depth k)) (Coords k) (ZMod (modulus k)) :=
  (Matrix.of C)ᵀ

theorem product (k : ℕ) (H : HSeed k) (v : View k) :
    asMatrix k (matrix k H v) = (Matrix.of H)ᵀ * augmented k (raw k v) := by
  ext j i
  rcases i with _|a|c
  · exact dotProduct_comm (rhs k (raw k v)) (fun i ↦ H i j)
  · exact dotProduct_comm (fun i ↦ (raw k v).1 a (index k i)) (fun i ↦ H i j)
  · change H c j = ∑ i, H i j * (1 : Mat (modulus k) (rows k) (rows k)) i c
    simp [Matrix.one_apply,mul_ite]

def residual (k : ℕ) (X : Batch k) (t : Secret k) :=
  (X.2 - vecMul (binaryEmbed t) X.1) ∘ index k

def candidate (k : ℕ) (v : View k) (t : Secret k) :=
  witness k t (residual k (raw k v) t)

theorem kernel (k : ℕ) (H : HSeed k) (v : View k) (t : Secret k) :
    asMatrix k (matrix k H v) *ᵥ candidate k v t = 0 := by
  let X := raw k v
  let e := residual k X t
  let b : Matrix (Fin (rows k)) Unit (ZMod (modulus k)) := fun j _ ↦ rhs k X j
  have he : b *ᵥ (fun _ ↦ -1) = -rhs k X := by
    funext j
    simp [mulVec,dotProduct,b]
  have hm := Matrix.fromCols_mulVec_sumElim b (systematic k X) (fun _ ↦ -1)
    (Sum.elim (binaryEmbed t) e)
  rw [he,evaluate] at hm
  have hr : (vecMul (binaryEmbed t) X.1) ∘ index k + e = rhs k X := by
    funext j
    simp [e,residual,rhs]
  rw [hr,neg_add_cancel] at hm
  have h : augmented k X *ᵥ candidate k v t = 0 := hm
  rw [product,← Matrix.mulVec_mulVec,h,Matrix.mulVec_zero]

def Short (k : ℕ) (u : Coords k → ZMod (modulus k)) :=
  ∀ i, (LatticeCrypto.centeredRepr (u i)).natAbs ≤ wideRadius k

theorem short_iff (k : ℕ) (v : View k) (t : Secret k) :
    Short k (candidate k v t) ↔ accepts k (raw k v) t := by
  constructor
  · exact fun h j ↦ h (.inr (.inr j))
  intro h i
  have hu : (LatticeCrypto.centeredRepr (1 : ZMod (modulus k))).natAbs ≤ wideRadius k := by
    have hb := TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 1
    rw [Nat.cast_one] at hb
    exact hb.trans (Nat.succ_le_of_lt (by unfold wideRadius GSWOneCircular.weight radius; positivity))
  rcases i with _|a|c
  · simpa only [candidate,witness,Sum.elim_inl,LatticeCrypto.centeredRepr_natAbs_neg] using hu
  · cases ha : t a <;> simp [candidate,witness,binaryEmbed,ha,hu]
    simpa using (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
      (Nat.zero_le (wideRadius k))
  exact h c

abbrev Solution (k : ℕ) := Coords k → ZMod (modulus k)

def Solves (k : ℕ) (C : Columns k) (u : Solution k) :=
  u ≠ 0 ∧ Short k u ∧ asMatrix k C *ᵥ u = 0

theorem solves_iff (k : ℕ) (H : HSeed k) (v : View k) (t : Secret k) :
    Solves k (matrix k H v) (candidate k v t) ↔ accepts k (raw k v) t := by
  have hn : candidate k v t ≠ 0 := nonzero k t _
  simp only [Solves,short_iff,kernel,and_true]
  exact and_iff_right hn

open scoped Classical

noncomputable def jointSuccess (k : ℕ) (f : Guess k) :=
  expectation ($ᵗ HSeed k) fun H ↦
    expectation (real (native k) (dimension k) (publicSamples k) (fresh k)) fun v ↦
      if Solves k (matrix k H v) (candidate k v (f v)) then (1:ℝ) else 0

theorem exact_score (k : ℕ) (f : Guess k) : jointSuccess k f = Rows.score k f := by
  unfold jointSuccess
  rw [← expectation_const ($ᵗ HSeed k) (Rows.score k f)]
  apply congrArg (expectation _)
  funext H
  unfold Rows.score
  apply congrArg (expectation _)
  funext v
  exact if_congr (solves_iff k H v (f v)) rfl rfl

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

/-- Only the matrix marginal is statistically close to uniform. The candidate
uses the full native stored view associated with the matrix. -/
theorem circular_iff_joint (hl : Hard dimension) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ k, Guess k),
      (∀ k j, Builds (wires k) {fun x ↦ F k x j} (B.eval k)) →
      negligible (fun k ↦ ENNReal.ofReal (jointSuccess k (F k))) := by
  simp_rw [exact_score]
  exact circular_iff_prefix hl

noncomputable def checkSolution (k : ℕ) (S : Columns k → ProbComp (Solution k))
    (C : Columns k) : ProbComp Bool :=
  (fun u ↦ decide (Solves k C u)) <$> S C

noncomputable def successOn (k : ℕ) (S : Columns k → ProbComp (Solution k))
    (P : ProbComp (Columns k)) :=
  Pr[= true | P >>= checkSolution k S].toReal

/-- Any solver receiving only the matrix transfers to the uniform game. -/
theorem transfer (S : ∀ k, Columns k → ProbComp (Solution k))
    (hs : negligible (fun k ↦ ENNReal.ofReal (successOn k (S k) ($ᵗ Columns k)))) :
    negligible (fun k ↦ ENNReal.ofReal (successOn k (S k) (projected k))) := by
  have hu := uniform (fun k ↦ checkSolution k (S k))
  refine negligible_of_le ?_ (negligible_ofReal_add hu hs)
  intro k
  apply ENNReal.ofReal_le_ofReal
  unfold successOn ProbComp.boolDistAdvantage
  exact sub_le_iff_le_add.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection

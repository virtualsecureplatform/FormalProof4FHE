import FormalProof4FHE.LWE.GSWOneCircularStoredParityPublic

/-! # Simultaneous separation of binary secrets by ordinary public rows -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto TFHE.NoiseBounds

section Generic
variable {q n m p : ℕ} [NeZero q]
local notation "Mat" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Vec" => Fin m → ZMod q
local notation "Out" => Fin p → ZMod q

theorem projection (ι : Fin p ↪ Fin m) (F : Out → ℝ) :
    (𝔼 y : Vec, F (y ∘ ι)) = 𝔼 u, F u := by
  classical
  have h (u : Out) : (𝔼 y : Vec, F (y ∘ ι + u)) = 𝔼 y : Vec, F (y ∘ ι) := by
    let v : Vec := Function.extend ι u 0
    refine Fintype.expect_equiv (Equiv.addRight v) _ _ fun y ↦ ?_
    congr 1
    funext i
    simp [v,Function.Injective.extend_apply ι.injective]
  calc
    _ = 𝔼 u, 𝔼 y : Vec, F (y ∘ ι + u) := by simp only [h,Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm]
      have he (y : Vec) : (𝔼 u, F (y ∘ ι + u)) = 𝔼 u, F u :=
        Fintype.expect_equiv (Equiv.addLeft (y ∘ ι)) _ _ fun _ ↦ rfl
      simp only [he,Finset.expect_const Finset.univ_nonempty]

def narrowBox (E : ℕ) (v : Out) := ∀ j, (centeredRepr (v j)).natAbs ≤ E
open scoped Classical

theorem fraction (E : ℕ) :
    (𝔼 v : Out, if narrowBox E v then (1:ℝ) else 0) ≤
      (2*(E:ℝ)+1)^p / (q:ℝ)^p := by
  have hc : Fintype.card {v : Out // narrowBox E v} ≤ (2*E+1)^p := by
    let W := {b : ZMod q // (centeredRepr b).natAbs ≤ E}
    let f : {v : Out // narrowBox E v} → (Fin p → W) := fun v j ↦ ⟨v.val j,v.property j⟩
    have hi : Function.Injective f := fun _ _ h ↦
      Subtype.ext (funext fun j ↦ congrArg Subtype.val (congrFun h j))
    refine (Fintype.card_le_of_injective f hi).trans ?_
    rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_left (by
      simpa only [W,sub_zero] using GSWQuadraticPreimageRowSupport.card_verification_window_le E
        (0 : ZMod q)) _
  rw [Fintype.card_subtype] at hc
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hc

variable (ι : Fin p ↪ Fin m) (E : ℕ)

def Close (A : Mat) (s t : Bits n) :=
  s ≠ t ∧ narrowBox (E+E) ((vecMul (binaryEmbed s) A - vecMul (binaryEmbed t) A) ∘ ι)

noncomputable def collisions (A : Mat) :=
  ∑ s : Bits n, ∑ t : Bits n, if Close ι E A s t then (1:ℝ) else 0

theorem count_bound :
    (𝔼 A : Mat, collisions ι E A) ≤ (2:ℝ)^(n+n) * (2*((E+E:ℕ):ℝ)+1)^p / (q:ℝ)^p := by
  let r := (2*((E+E:ℕ):ℝ)+1)^p / (q:ℝ)^p
  simp only [collisions,Finset.expect_sum_comm]
  refine le_trans (b := ∑ _s : Bits n, ∑ _t : Bits n, r)
    (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_) ?_
  · by_cases h : s = t
    · subst t
      simp [Close]
      unfold r
      positivity
    let F := fun y : Out ↦ if narrowBox (E+E) y then (1:ℝ) else 0
    have he := uniform_difference s t h (0 : Vec) (fun y ↦ F (y ∘ ι))
    simp only [add_zero] at he
    rw [projection ι F] at he
    refine le_trans (b := 𝔼 y, F y) ?_ (fraction (E+E))
    rw [← he]
    exact Finset.expect_le_expect fun A _ ↦ by simp [Close,h,F]
  · simp [Bits,r,pow_add,mul_div_assoc,mul_assoc]

end Generic
def rows (k : ℕ) := (dimension k + dimension k + k) / (k-2) + 1

theorem enough (k : ℕ) (hk : 3 ≤ k) :
    dimension k + dimension k + k ≤ (k-2) * rows k :=
  (Nat.lt_mul_div_succ _ (by omega : 0 < k-2)).le

theorem available (k : ℕ) : rows k ≤ publicSamples k := by
  by_cases hk : k = 0
  · subst k
    decide
  have h : dimension k + dimension k + k ≤ growth k + 2*k := by
    have h2 : 2 ≤ scale k ^ 2 := by
      exact le_trans (by decide : 2 ≤ 2^2) (Nat.pow_le_pow_left (by unfold scale; omega) 2)
    unfold growth
    nlinarith
  unfold rows publicSamples
  exact Nat.succ_le_succ ((Nat.div_le_self _ _).trans h)

def index (k : ℕ) : Fin (rows k) ↪ Fin (count k) where
  toFun j := publicColumn (native k) (Fin.castLE (available k) j)
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    exact Fin.ext he

abbrev Mask (k : ℕ) := Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (modulus k))

theorem margin_rows (k : ℕ) (hk : 3 ≤ k) :
    (𝔼 A : Mask k, collisions (index k) (wideRadius k) A) ≤ (1/2:ℝ)^k := by
  refine (count_bound (index k) (wideRadius k)).trans ?_
  have hp : 0 < wideRadius k := by unfold wideRadius weight radius; positivity
  have hq : 0 < modulus k := by unfold modulus; positivity
  have he : 2^(k-2) * (2*(wideRadius k + wideRadius k)+1) ≤ modulus k := by
    rw [← radius_eq k (by omega),show scale k = k-2+3 by unfold scale; omega,
      pow_add, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by norm_num; omega)
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_right_comm,← pow_add]
  exact_mod_cast (Nat.mul_le_mul_right ((2*(wideRadius k + wideRadius k)+1)^rows k)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (enough k hk))).trans
    (by rw [pow_mul,← mul_pow]; exact Nat.pow_le_pow_left he _)

noncomputable def cost (k : ℕ) (x : Sample k) :=
  collisions (index k) (wideRadius k) x.2.1

theorem average_cost (k : ℕ) (hk : 3 ≤ k) :
    expectation (target k) (cost k) ≤ (1/2:ℝ)^k := by
  rw [target,expectation_map]
  simp only [source,Pair.instanceDraw,Span.bind_E,expectation_pure,cost,actual,Prod.fst_add,add_zero]
  have he (A : Mask k) : expectation (ProbComp.sampleIID (count k) (fresh k))
      (fun _ ↦ collisions (index k) (wideRadius k) A) = collisions (index k) (wideRadius k) A :=
    expectation_const _ _
  simp_rw [he]
  rw [expectation_const,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact margin_rows k hk

def accepts (k : ℕ) (X : Batch k) (t : Secret k) : Prop :=
  narrowBox (wideRadius k) ((X.2 - vecMul (binaryEmbed t) X.1) ∘ index k)

theorem actual_accepts (k : ℕ) (x : Sample k) (hx : x ∈ support (target k)) :
    accepts k x.2 x.1 := by
  rw [target,support_map,Set.mem_image] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  intro j
  have hz : signal (native k) (publicSamples k) y.1 (index k j) = 0 :=
    GSWMixedRandomization.jointSignal_public _ _ (Fin.castLE (available k) j)
  simp only [Function.comp_apply,actual,Prod.fst_add,Prod.snd_add,Pi.sub_apply,Pi.add_apply,
    hz,add_zero]
  exact valid_source k y hy _

theorem separated (k : ℕ) (X : Batch k) (s t : Secret k)
    (hs : accepts k X s) (ht : accepts k X t) (hne : s ≠ t) :
    1 ≤ collisions (index k) (wideRadius k) X.1 := by
  have hc : Close (index k) (wideRadius k) X.1 s t := by
    refine ⟨hne,fun j ↦ ?_⟩
    have h := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (ht j) (hs j))
    simp only [Function.comp_apply,Pi.sub_apply,sub_sub_sub_cancel_left] at h
    exact h
  unfold collisions
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ ?_) (Finset.mem_univ s))
  · refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ ?_) (Finset.mem_univ t))
    · rw [ite_eq_left hc]
    split <;> norm_num
  exact Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num

open GSWMixedStoredView
open scoped Classical

noncomputable def score (k : ℕ) (f : Guess k) :=
  expectation (real (native k) (dimension k) (publicSamples k) (fresh k))
    (fun v ↦ if accepts k (readView (native k) (maskingView (native k) v)) (f v)
      then (1:ℝ) else 0)

theorem cost_nonneg (k : ℕ) (y : Sample k) : 0 ≤ cost k y := by
  unfold cost collisions
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num

theorem comparison (k : ℕ) (hk : 3 ≤ k) (F : ∀ k, Guess k) :
    wins k (F k) ≤ score k (F k) ∧ score k (F k) ≤ wins k (F k) + (1/2:ℝ)^k := by
  let H : Sample k → ℝ := fun y ↦ if F k (display k y) = y.1 then 1 else 0
  let V : Sample k → ℝ := fun y ↦ if accepts k y.2 (F k (display k y)) then 1 else 0
  have hh : wins k (F k) = expectation (target k) H := by
    rw [diagonal,target,expectation_map]
    rfl
  have hv : score k (F k) = expectation (target k) V := by
    rw [score,expectation_congr_evalDist (operational k),expectation_map]
    simp only [V,display,readView_storeTranscript]
    apply congrArg (expectation _)
    funext y
    exact if_congr Iff.rfl rfl rfl
  have hb (y : Sample k) (hy : y ∈ support (target k)) :
      H y ≤ V y ∧ V y ≤ H y + cost k y := by
    have hs := actual_accepts k y hy
    by_cases ht : F k (display k y) = y.1
    · simp only [H,V,ht,ite_true,hs]
      exact ⟨le_rfl,le_add_of_nonneg_right (cost_nonneg k y)⟩
    simp only [H,V,ht,ite_false,zero_add]
    split
    · rename_i h
      exact ⟨zero_le_one,separated k _ _ _ hs h (Ne.symm ht)⟩
    exact ⟨le_rfl,cost_nonneg k y⟩
  rw [hh,hv]
  constructor
  · unfold expectation
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : y ∈ support (target k)
    · exact mul_le_mul_of_nonneg_left (hb y hy).1 ENNReal.toReal_nonneg
    simp [probOutput_eq_zero_of_not_mem_support hy]
  refine le_trans ?_ (add_le_add le_rfl (average_cost k hk))
  rw [← expectation_add]
  unfold expectation
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : y ∈ support (target k)
  · exact mul_le_mul_of_nonneg_left (hb y hy).2 ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support hy]

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

theorem circular_iff_prefix (hl : Hard dimension) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ k, Guess k),
      (∀ k j, Builds (wires k) {fun x ↦ F k x j} (B.eval k)) →
      negligible (fun k ↦ ENNReal.ofReal (score k (F k))) := by
  rw [circular_iff_oneWay hl]
  constructor
  · intro hw B F hf
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (hw B F hf)
      DiscreteGaussianTail.half_pow_negligible)
    filter_upwards [Filter.eventually_ge_atTop 3] with k hk
    exact ENNReal.ofReal_le_ofReal (comparison k hk F).2
  intro hv B F hf
  refine negligible_of_eventuallyLE ?_ (hv B F hf)
  filter_upwards [Filter.eventually_ge_atTop 3] with k hk
  exact ENNReal.ofReal_le_ofReal (comparison k hk F).1

def systematic (k : ℕ) (X : Batch k) :
    Matrix (Fin (rows k)) (Fin (dimension k) ⊕ Fin (rows k)) (ZMod (modulus k)) :=
  Matrix.fromCols (fun j i ↦ X.1 i (index k j)) 1

def rhs (k : ℕ) (X : Batch k) := X.2 ∘ index k

theorem evaluate (k : ℕ) (X : Batch k) (t : Secret k) (e : Fin (rows k) → ZMod (modulus k)) :
    systematic k X *ᵥ Sum.elim (binaryEmbed t) e =
      (vecMul (binaryEmbed t) X.1) ∘ index k + e := by
  let A : Matrix (Fin (rows k)) (Fin (dimension k)) (ZMod (modulus k)) :=
    fun j i ↦ X.1 i (index k j)
  refine (Matrix.fromCols_mulVec_sumElim A 1 (binaryEmbed t) e).trans ?_
  rw [Matrix.one_mulVec]
  exact congrArg (· + e) (funext fun j ↦ dotProduct_comm (A j) (binaryEmbed t))

theorem preimage (k : ℕ) (X : Batch k) (t : Secret k) :
    accepts k X t ↔ ∃ e : Fin (rows k) → ZMod (modulus k),
      narrowBox (wideRadius k) e ∧
      systematic k X *ᵥ Sum.elim (binaryEmbed t) e = rhs k X := by
  constructor
  · intro h
    refine ⟨_,h,?_⟩
    rw [evaluate]
    funext j
    simp [rhs]
  rintro ⟨e,he,h⟩
  rw [evaluate] at h
  have heq : (X.2 - vecMul (binaryEmbed t) X.1) ∘ index k = e := by
    change rhs k X - (vecMul (binaryEmbed t) X.1) ∘ index k = e
    rw [← h,add_sub_cancel_left]
  unfold accepts
  rwa [heq]

abbrev Coords (k : ℕ) := Unit ⊕ (Fin (dimension k) ⊕ Fin (rows k))

def augmented (k : ℕ) (X : Batch k) :
    Matrix (Fin (rows k)) (Coords k) (ZMod (modulus k)) :=
  Matrix.fromCols (fun j _ ↦ rhs k X j) (systematic k X)

def witness (k : ℕ) (t : Secret k) (e : Fin (rows k) → ZMod (modulus k)) :
    Coords k → ZMod (modulus k) :=
  Sum.elim (fun _ ↦ -1) (Sum.elim (binaryEmbed t) e)

theorem normalized (k : ℕ) (X : Batch k) (t : Secret k) :
    accepts k X t ↔ ∃ e : Fin (rows k) → ZMod (modulus k),
      narrowBox (wideRadius k) e ∧ augmented k X *ᵥ witness k t e = 0 := by
  rw [preimage]
  apply exists_congr
  intro e
  let b : Matrix (Fin (rows k)) Unit (ZMod (modulus k)) := fun j _ ↦ rhs k X j
  have he : b *ᵥ (fun _ ↦ -1) = -rhs k X := by
    funext j
    simp [mulVec,dotProduct,b]
  have hm := Matrix.fromCols_mulVec_sumElim b (systematic k X) (fun _ ↦ -1)
    (Sum.elim (binaryEmbed t) e)
  rw [he] at hm
  change _ ↔ _ ∧ Matrix.fromCols b (systematic k X) *ᵥ
    Sum.elim (fun _ ↦ -1) (Sum.elim (binaryEmbed t) e) = 0
  rw [hm,neg_add_eq_zero]
  exact and_congr_right fun _ ↦ eq_comm

theorem nonzero (k : ℕ) (t : Secret k) (e : Fin (rows k) → ZMod (modulus k)) :
    witness k t e ≠ 0 := by
  have h : 1 < modulus k := by
    unfold modulus
    exact one_lt_pow₀ (by decide) (by unfold scale; positivity)
  let _ : Fact (1 < modulus k) := ⟨h⟩
  intro hz
  have hh := congrFun hz (Sum.inl ())
  exact neg_ne_zero.mpr (one_ne_zero : (1 : ZMod (modulus k)) ≠ 0) hh

noncomputable def kernelScore (k : ℕ) (f : Guess k) :=
  expectation (real (native k) (dimension k) (publicSamples k) (fresh k)) fun v ↦
    let X := readView (native k) (maskingView (native k) v)
    if ∃ e : Fin (rows k) → ZMod (modulus k), narrowBox (wideRadius k) e ∧
      augmented k X *ᵥ witness k (f v) e = 0 then (1:ℝ) else 0

theorem kernel_score (k : ℕ) (f : Guess k) : score k f = kernelScore k f := by
  unfold score kernelScore
  apply congrArg (expectation _)
  funext v
  exact if_congr (normalized k _ _) rfl rfl

theorem circular_iff_kernel (hl : Hard dimension) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ k, Guess k),
      (∀ k j, Builds (wires k) {fun x ↦ F k x j} (B.eval k)) →
      negligible (fun k ↦ ENNReal.ofReal (kernelScore k (F k))) := by
  simp_rw [← kernel_score]
  exact circular_iff_prefix hl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows

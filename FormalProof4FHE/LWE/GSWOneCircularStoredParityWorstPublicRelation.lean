import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPosterior

/-! # Uniqueness for unrestricted coefficients on all public rows -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "P" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := P)
local notation "save" => storeTranscript (native k) (n := N) (p := P)
local notation "V" => Fin N → R

noncomputable def drift (v : V) (u : Bits P) : Mask k :=
  Matrix.of fun i ↦ Function.extend row (fun j ↦ if u j then v i else 0) 0

theorem phase (z v : V) (A : Mask k) (u : Bits P) (j : Fin P) :
    (z ᵥ* (A + drift k v u)) (row j) =
      (z ᵥ* A) (row j) + if u j then v ⬝ᵥ z else 0 := by
  have hi : Function.Injective row := by
    intro i j h
    have he := congrArg Fin.val h
    exact Fin.ext he
  rw [vecMul_add,Pi.add_apply]
  congr 1
  rw [vecMul,dotProduct_comm]
  cases hu : u j <;> simp [drift,hi.extend_apply,hu,dotProduct]

def near (z : V) (e : Body k) (A : Mask k) : Prop :=
  narrowBox E ((z ᵥ* A + e) ∘ row)

theorem unique (z v : V) (e : Body k) (A : Mask k) (hv : 2 * E < Dual.mag (v ⬝ᵥ z)) :
    ∀ u w, near k z e (A + drift k v u) → near k z e (A + drift k v w) → u = w := by
  have h (u w : Bits P) (hu : near k z e (A + drift k v u))
      (hw : near k z e (A + drift k v w)) (j : Fin P) (hu' : u j = true)
      (hw' : w j = false) : False := by
    have hm := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (hu j) (hw j))
    simp only [Function.comp_apply,Pi.add_apply,phase,hu',hw',ite_true,Bool.false_eq_true,
      ite_false,add_zero,add_sub_add_right_eq_sub,add_sub_cancel_left] at hm
    exact (not_le.mpr hv) (by rw [two_mul]; exact hm)
  intro u w hu hw
  funext j
  cases ha : u j <;> cases hb : w j <;> first | rfl | exact (h u w hu hw j ha hb).elim |
    exact (h w u hw hu j hb ha).elim

theorem near_bound (hk : 3 ≤ k) (z : V) (e : Body k) (hz : z ≠ 0) :
    (𝔼 A, if near k z e A then (1:ℝ) else 0) ≤ (1/2:ℝ)^P := by
  have hp : 0 < E := by unfold wideRadius weight radius; positivity
  have hq : 8 * E < modulus k := by
    rw [← radius_eq k (by omega)]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide : 8 < 2^4)
      (Nat.pow_le_pow_right (by decide) (by unfold scale; omega))) hp
  obtain ⟨v,hv⟩ := Dual.far z hz E hq
  let F := fun A ↦ if near k z e A then (1:ℝ) else 0
  have ht (u) : (𝔼 A, F (A + drift k v u)) = 𝔼 A, F A :=
    Fintype.expect_equiv (Equiv.addRight (drift k v u)) _ _ fun _ ↦ rfl
  change (𝔼 A, F A) ≤ _
  have hav : (𝔼 A, F A) = 𝔼 u, 𝔼 A, F (A + drift k v u) := by
    simp only [ht,Finset.expect_const Finset.univ_nonempty]
  rw [hav]
  rw [Finset.expect_comm]
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := Mask k)) ((1/2:ℝ)^P)]
  refine Finset.expect_le_expect fun A _ ↦ ?_
  by_cases h : ∃ u, near k z e (A + drift k v u)
  · obtain ⟨w,hw⟩ := h
    refine le_trans (b := 𝔼 u : Bits P, if u = w then (1:ℝ) else 0) ?_ ?_
    · refine Finset.expect_le_expect fun u _ ↦ ?_
      unfold F
      split
      next hu => rw [ite_eq_left (unique k z v e A hv u w hu hw)]
      split <;> norm_num
    rw [Fintype.expect_eq_sum_div_card]
    simp [Bits,one_div]
  push Not at h
  simp only [F,ite_eq_right (h _),Finset.expect_const Finset.univ_nonempty]
  positivity


abbrev PairVec := R × (V)

noncomputable def charge (e : Body k) (A : Mask k) :=
  ∑ w : PairVec k, if w.2 ≠ 0 ∧ near k w.2 (w.1 • e) A then (1:ℝ) else 0

theorem charge_bound (hk : 3 ≤ k) (e : Body k) :
    (𝔼 A, charge k e A) ≤ (1/2:ℝ)^k := by
  unfold charge
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _ : PairVec k, (1/2:ℝ)^P) (Finset.sum_le_sum fun w _ ↦ ?_) ?_
  · by_cases h : w.2 = 0
    · simp only [h,ne_eq,not_true_eq_false,false_and,ite_false,Finset.expect_const Finset.univ_nonempty]
      positivity
    simpa only [ne_eq, h,not_false_eq_true,true_and] using near_bound k hk w.2 (w.1 • e) h
  have hc : Fintype.card (PairVec k) = 2 ^ growth k := by
    simp only [PairVec,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    rw [GSWQuadraticPreimageParameters.growth,Nat.mul_comm (dimension k + 1),pow_mul 2 (scale k ^ 2) (dimension k + 1),
      pow_succ (2 ^ (scale k ^ 2)) (dimension k),mul_comm]
    unfold modulus
    rfl
  rw [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    one_div,inv_pow,inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀
      (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold publicSamples; omega)


def accepts (X : Batch k) (w : PairVec k) :=
  w ≠ 0 ∧ narrowBox E ((w.1 • X.2 - w.2 ᵥ* X.1) ∘ row)

def decode (w : PairVec k) : Secret k := fun i ↦ decide (w.2 i ≠ 0)

def keyData (s : Secret k) (A : Mask k) (e : Body k) : Batch k :=
  (A, StoredParity.center (native k) P A s + e)

theorem expands (s : Secret k) (A : Mask k) (e : Body k) (w : PairVec k)
    (hw : accepts k (keyData k s A e) w) :
    near k (w.1 • binaryEmbed s - w.2) (w.1 • e) A := by
  intro j
  have hz : StoredParity.signal (native k) P s (row j) = 0 :=
    GSWMixedRandomization.jointSignal_public _ _ j
  have h := hw.2 j
  simp only [Function.comp_apply,keyData,StoredParity.center,Pi.sub_apply,Pi.smul_apply,
    Pi.add_apply,hz,smul_zero,add_zero,smul_add] at h
  simp only [Function.comp_apply,sub_vecMul,smul_vecMul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    sub_add_eq_add_sub]
  exact h

theorem extract (s : Secret k) (w : PairVec k) (hw : w ≠ 0)
    (hz : w.1 • binaryEmbed s - w.2 = 0) : decode k w = s := by
  have he := sub_eq_zero.mp hz
  have hn : w.1 ≠ 0 := by
    intro ha
    apply hw
    exact Prod.ext ha (by rw [← he,ha,zero_smul]; rfl)
  funext i
  simp only [decode,← he,Pi.smul_apply,binaryEmbed,smul_eq_mul]
  cases s i <;> simp [hn]


theorem pay (s : Secret k) (A : Mask k) (e : Body k) (w : PairVec k) :
    (if accepts k (keyData k s A e) w then (1:ℝ) else 0) ≤
      (if decode k w = s then (1:ℝ) else 0) + charge k e A := by
  have hn (u : PairVec k) : 0 ≤
      if u.2 ≠ 0 ∧ near k u.2 (u.1 • e) A then (1:ℝ) else 0 := by split <;> norm_num
  have hp : 0 ≤ charge k e A := Finset.sum_nonneg fun u _ ↦ hn u
  split
  next h =>
    split
    · exact le_add_of_nonneg_right hp
    next he =>
      rw [zero_add]
      let u : PairVec k := (w.1,w.1 • binaryEmbed s - w.2)
      have hu : u.2 ≠ 0 := fun hz ↦ he (extract k s w h.1 hz)
      unfold charge
      refine le_trans ?_ (Finset.single_le_sum (fun t _ ↦ hn t) (Finset.mem_univ u))
      exact le_of_eq (ite_eq_left (And.intro hu (expands k s A e w h))).symm
  exact add_nonneg (by split <;> norm_num) hp

abbrev Solver := View k → PairVec k
variable (g : Solver k)

noncomputable def rate :=
  expectation (real (native k) N P (fresh k)) fun v ↦
    if accepts k (raw k v) (g v) then (1:ℝ) else 0

theorem upper (hk : 3 ≤ k) :
    rate k g ≤ wins k (decode k ∘ g) + (1/2:ℝ)^k := by
  rw [rate,expectation_congr_evalDist (real_normalized _ _ _ _),mean_score]
  conv_rhs => rhs; rw [← expectation_const ($ᵗ Secret k) ((1/2:ℝ)^k)]
  rw [← expectation_add,Span.bind_E]
  apply Span.mono_E
  intro s
  rw [score,chance,← RandomCheck.indicator,expectation_map]
  simp only [fixedRealView,GSWBinaryRandomization.realView,Span.bind_E,expectation_pure,
    raw,readView_storeTranscript,Function.comp_apply]
  rw [Correction.Affine.Rigidity.Public.swap,Correction.Affine.Rigidity.Public.swap
    ($ᵗ Mask k)]
  conv_rhs => rhs; rw [← expectation_const (ProbComp.sampleIID M (fresh k)) ((1/2:ℝ)^k)]
  rw [← expectation_add]
  apply Span.mono_E
  intro e
  have hb : expectation ($ᵗ Mask k) (charge k e) ≤ (1/2:ℝ)^k := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    exact charge_bound k hk e
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [← expectation_add]
  apply Span.mono_E
  intro A
  exact pay k s A e (g (save (keyData k s A e)))


def liftGuess (f : Guess k) : Solver k := fun v ↦ (1,binaryEmbed (f v))

theorem lower (f : Guess k) : wins k f ≤ rate k (liftGuess k f) := by
  rw [rate,expectation_congr_evalDist (real_normalized _ _ _ _),mean_score,Span.bind_E]
  apply Span.mono_E
  intro s
  rw [score,chance,← RandomCheck.indicator,expectation_map,Span.bind_E]
  simp only [expectation_pure,raw,readView_storeTranscript,liftGuess]
  unfold expectation
  apply Finset.sum_le_sum
  intro X _
  let p := fixedRealView (p := P) (native k) (fresh k) s
  by_cases hx : X ∈ support p
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split
    next h =>
      rw [h]
      apply le_of_eq
      symm
      apply ite_eq_left
      constructor
      · have hm : 1 < modulus k := by
          unfold modulus
          exact one_lt_pow₀ (by decide) (by unfold scale; positivity)
        let _ : Fact (1 < modulus k) := ⟨hm⟩
        exact fun he ↦ (one_ne_zero : (1:R) ≠ 0) (congrArg Prod.fst he)
      intro j
      have hv := valid k s X hx
      rw [StoredParity.check,decide_eq_true_eq] at hv
      have hz : StoredParity.signal (native k) P s (row j) = 0 :=
        GSWMixedRandomization.jointSignal_public _ _ j
      simpa only [StoredParity.center,Function.comp_apply,one_smul,Pi.sub_apply,
        Pi.add_apply,hz,add_zero] using hv (row j)
    split <;> norm_num
  unfold p at hx
  simp [probOutput_eq_zero_of_not_mem_support hx]

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has constant)

def Small (a : ℕ) : Prop :=
  Has (Circuit.wires k) (width k) (fun v ↦ (g v).1) a ∧
  ∀ i, Has (Circuit.wires k) (width k) (fun v ↦ (g v).2 i) a

theorem lift_small (f : Guess k) {a : ℕ} (hf : Fits k f a) :
    Small k (liftGuess k f) (width k * (a+0+1)) := by
  refine ⟨(constant 1).budget (Nat.zero_le _),?_⟩
  intro i
  exact IntervalCover.Circuit.Gates.Validation.select (hf i) (constant 1)

theorem decode_small {a : ℕ} (hg : Small k g a) :
    Fits k (decode k ∘ g) (window (width k) a + 1 + 0 + 1) := by
  intro i
  have hb := allZero (show modulus k = 2^width k by unfold modulus; rfl)
    (fun v (_ : Unit) ↦ (g v).2 i) (fun _ ↦ hg.2 i)
  have hc := combine hb (Builds.constant _ false) (fun b _ ↦ !b)
  simpa [funext_iff,decode,Function.comp_def] using hc


def Secure : Prop :=
  ∀ (B : Polynomial ℕ) (G : ∀ j, Solver j), (∀ j, Small j (G j) (B.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (rate j (G j)))

theorem oneWay_iff : OneWay ↔ Secure := by
  let W : Polynomial ℕ := (Polynomial.X + 1)^2
  have hw (j : ℕ) : W.eval j = width j := by
    simp only [W,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    rfl
  constructor
  · intro ho B G hg
    have hf : ∀ j, Fits j (decode j ∘ G j)
        ((B + W + (B + W) + 1 + 1 + 0 + 1).eval j) := by
      intro j
      simp only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_zero,hw]
      exact decode_small j _ (hg j)
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (ho _ _ hf)
      DiscreteGaussianTail.half_pow_negligible)
    filter_upwards [Filter.eventually_ge_atTop 3] with j hj
    exact ENNReal.ofReal_le_ofReal (upper j _ hj)
  intro hs B F hf
  have hg : ∀ j, Small j (liftGuess j (F j)) ((W * (B + 0 + 1)).eval j) := by
    intro j
    simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_zero,hw]
    exact lift_small j _ (hf j)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (lower j _)) (hs _ _ hg)

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure :=
  (circular_iff_oneWay hl).trans oneWay_iff

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation

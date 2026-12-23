import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountPermutation
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationErrorBits

/-! # One public error parity and a binary inner product -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.SingleError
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
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Disclosure.Selective.Counts (nearby permute_event permute_lower slack slack_small)
open ErrorBits (parity parity_val)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)


local notation "gen" => keygen (n := N) (p := pub) (native k) (fresh k)
local notation "U" => Fin N → Span.F₂

variable (j : Fin (publicSamples k)) (D : View k → Bool)

def noise (s : Secret k) (X : Batch k) : R :=
  X.2 (row j) - (binaryEmbed s ᵥ* X.1) (row j)

def low (x : R) := decide (x.val % 2 = 1)

def offset (u : Secret k) : Batch k :=
  (Matrix.of fun i l ↦ if l = row j then binaryEmbed u i else 0,0)

theorem shift (s u : Secret k) (X : Batch k) :
    noise k j s (X + offset k j u) = noise k j s X - (Query.overlap s u : R) := by
  simp only [noise,offset,Prod.fst_add,Prod.snd_add,add_zero,vecMul_add,Pi.add_apply,Pi.zero_apply]
  simp only [vecMul,Matrix.of_apply,ite_true,Query.inner]
  abel

theorem close (hk : 7 ≤ k) (s u : Secret k) :
    nearby k s (fun X ↦ X + offset k j u) := by
  intro X l
  simp only [offset,Prod.fst_add,Prod.snd_add,add_sub_cancel_left,add_zero,sub_self,sub_zero,
    vecMul,Matrix.of_apply]
  by_cases h : l = row j
  · simp only [ite_eq_left h,Query.inner]
    refine (centeredRepr_natCast_natAbs_le _).trans ?_
    have ho : Query.overlap s u ≤ N := by
      unfold Query.overlap
      exact (Finset.sum_le_sum (s := Finset.univ) (g := fun _ ↦ 1)
        (fun i _ ↦ by split <;> omega)).trans (by simp)
    exact ho.trans ((Overlap.room k hk).le.trans (Nat.le_add_left _ _))
  simp only [ite_eq_right h,dotProduct, mul_zero,Finset.sum_const_zero]
  simpa using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
    (Nat.zero_le (narrowPrecision k + GSWOneCircular.weight k))

theorem low_code (x : R) : Span.code (low k x) = parity k x := by
  rw [low,← parity_val]
  generalize parity k x = b
  revert b
  decide

def sign (x : R) : ℝ := -(Span.vote (low k x) : ℝ)

def oracle (v : View k) (u : U) : ProbComp Bool :=
  pure (D (save (raw k v + offset k j ((Query.vectors N).symm u))))

def right (s : Secret k) (X : Batch k) := D (save X) = low k (noise k j s X)

theorem point (s u : Secret k) (X : Batch k) :
    sign k (noise k j s X) * (Span.vote (decide (Span.code (D (save (X + offset k j u))) =
      Query.form s (Query.vectors N u))) : ℝ) =
    2 * (if right k j D s (X + offset k j u) then (1:ℝ) else 0) - 1 := by
  have he : Query.form s (Query.vectors N u) = parity k (Query.overlap s u : R) := by
    rw [map_natCast]
    change dotProduct (binaryEmbed s) (binaryEmbed u) = (Query.overlap s u : ZMod 2)
    exact Query.inner _ _
  rw [he,sign,right,shift]
  generalize D (save (X + offset k j u)) = b
  generalize noise k j s X = x
  generalize (Query.overlap s u : R) = a
  rw [← low_code]
  have ht : Span.code (low k (x-a)) = Span.code (low k x) - Span.code (low k a) := by
    rw [low_code,low_code,low_code,map_sub]
  cases hx : low k x <;> cases ha : low k a <;> cases hd : low k (x-a) <;>
    rw [hx,ha,hd] at ht <;> first | contradiction | cases b <;> norm_num [Span.vote,Span.code]


noncomputable def rateAt (s : Secret k) :=
  expectation (freshKey s) fun X ↦ if right k j D s X then (1:ℝ) else 0

noncomputable def rate :=
  expectation ($ᵗ Secret k) (rateAt k j D)

noncomputable def corr (v : View k) (s : Secret k) :=
  sign k (noise k j s (raw k v)) * Span.bias (oracle k j D v) (Query.form s)

theorem sub_mean {A : Type} [Fintype A] (μ : ProbComp A) (f g : A → ℝ) :
    expectation μ (fun a ↦ f a - g a) = expectation μ f - expectation μ g := by
  simp only [expectation,mul_sub,Finset.sum_sub_distrib]

theorem corr_eq (s : Secret k) (X : Batch k) :
    corr k j D (save X) s =
      2 * (expectation ($ᵗ Secret k) fun u ↦
        if right k j D s (X + offset k j u) then (1:ℝ) else 0) - 1 := by
  unfold corr Span.bias Span.meanVote
  rw [Span.bind_E,← expectation_const_mul,← expectation_const_mul]
  conv_rhs => rhs; rw [← expectation_const ($ᵗ Secret k) (1:ℝ)]
  rw [← sub_mean]
  simp only [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  symm
  refine Fintype.expect_equiv (Query.vectors N) _ _ fun u ↦ ?_
  simp only [Span.agreement,oracle,raw,readView_storeTranscript,Equiv.symm_apply_apply,
    map_pure,expectation_pure]
  exact (point k j D s u X).symm


noncomputable def average :=
  expectation gen fun x ↦ corr k j D x.1 x.2

theorem abs_mean {A : Type} [Fintype A] (μ : ProbComp A) (F : A → ℝ) (c : ℝ)
    (h : ∀ a, |F a| ≤ c) : |expectation μ F| ≤ c := by
  rw [← expectation_const μ c]
  unfold expectation
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

theorem fixed (hk : 7 ≤ k) (s : Secret k) :
    |(expectation (freshKey s) fun X ↦ corr k j D (save X) s) -
      (2 * rateAt k j D s - 1)| ≤ 2 * slack k := by
  simp_rw [corr_eq]
  rw [sub_mean,expectation_const,expectation_const_mul,sub_sub_sub_cancel_right,← mul_sub,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Correction.Affine.Rigidity.Public.swap]
  conv_lhs => arg 1; rhs; rw [← expectation_const ($ᵗ Secret k) (rateAt k j D s)]
  rw [← sub_mean]
  apply abs_mean
  intro u
  have hi := (Equiv.addRight (offset k j u)).injective
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr
      (permute_event k s _ hi (close k j hk s u) (right k j D s)),
    sub_le_iff_le_add'.mpr (permute_lower k s _ hi (close k j hk s u) (right k j D s))⟩

theorem comparison (hk : 7 ≤ k) :
    |2 * rate k j D - 1| ≤ |average k j D| + (slack k + slack k) := by
  have hb : |average k j D - (2 * rate k j D - 1)| ≤ 2 * slack k := by
    rw [average,expectation_congr_evalDist
      (keygen_realView_evalDist (n := N) (p := pub) (native k) (fresh k))]
    simp only [Span.bind_E,expectation_pure]
    rw [rate,← expectation_const_mul]
    conv_lhs => arg 1; rhs; rhs; rw [← expectation_const ($ᵗ Secret k) (1:ℝ)]
    rw [← sub_mean,← sub_mean]
    exact abs_mean _ _ _ (fixed k j D hk)
  rw [abs_sub_comm] at hb
  linarith only [hb,abs_sub_abs_le_abs_sub (2 * rate k j D - 1) (average k j D)]


open IntervalCover.Circuit.Gates.Validation (votePoly vote_bound Decodes)
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval recover_size)

def decoder (p : ℕ) : Candidate k :=
  fun v ↦ Span.recover (Query.depth p k) (oracle k j D v) Query.basis

noncomputable def decoded (p : ℕ) :=
  StoredParity.success (fresh k) (native k) pub (decoder k j D p)

theorem search (p : ℕ) :
    |average k j D|^2 ≤ (N:ℝ) / 2^Query.depth p k +
      (4 * 2^Query.depth p k : ℝ) * decoded k j D p := by
  rw [average,sq_abs]
  refine (Query.jensen _ _).trans ?_
  unfold decoded StoredParity.success
  rw [← expectation_const_mul,← expectation_const gen ((N:ℝ) / 2^Query.depth p k),
    ← expectation_add]
  apply Span.mono_E
  intro x
  have hs (a : R) : (sign k a)^2 = 1 := by
    unfold sign Span.vote
    split <;> norm_num
  rw [corr,mul_pow,hs,one_mul]
  exact Span.recovery_bound _ (oracle k j D x.1) (Query.form x.2)
    Query.basis x.2 (Query.form_basis x.2)

theorem gates (p : ℕ) (B : Polynomial ℕ)
    (hd : Builds (Circuit.wires k) {D} (B.eval k)) :
    Decodes (Circuit.wires k) (decoder k j D p) ((votePoly p (queryPoly B)).eval k) := by
  refine recover_size (oracle k j D) Query.basis (b := (queryPoly B).eval k) ?_
    (vote_bound p k (queryPoly B))
  intro u
  refine ⟨Unit,inferInstance,fun _ ↦ 1,
    fun _ x ↦ D (save (raw k x + offset k j ((Query.vectors N).symm u))),
    fun _ ↦ zero_le_one,by simp,?_,?_⟩
  · intro _
    rw [query_eval]
    exact (Correction.translate (native k) pub (show modulus k = 2^W by unfold modulus; rfl)
      D hd (offset k j ((Query.vectors N).symm u))).budget (Nat.le_succ _)
  intro x
  simp [oracle]

def Unbiased (J : ∀ n, Fin (publicSamples n)) :=
  ∀ (B : Polynomial ℕ) (F : ∀ n, View n → Bool),
    (∀ n, Builds (Circuit.wires n) {F n} (B.eval n)) →
    negligible (fun n ↦ ENNReal.ofReal |2 * rate n (J n) (F n) - 1|)

theorem unbiased_of_oneWay (J : ∀ n, Fin (publicSamples n)) (h : OneWay) : Unbiased J := by
  intro B F hf
  let a := fun n ↦ |average n (J n) (F n)|
  let r := fun p n ↦ decoded n (J n) (F n) p
  have hr (p) : negligible (fun n ↦ ENNReal.ofReal (r p n)) := by
    choose f hb hu using fun n ↦ fixing n _ _ (gates n (J n) (F n) p B (hf n))
    exact negligible_of_le (fun n ↦ ENNReal.ofReal_le_ofReal (hu n)) (h _ f hb)
  have ha : negligible (fun n ↦ ENNReal.ofReal (a n / 2)) := by
    refine Query.decay (d := dimension) (fun _ ↦ le_rfl) _ r
      (fun _ ↦ div_nonneg (abs_nonneg _) (by norm_num)) ?_ ?_ hr
    · intro p n
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    intro p n
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact search n _ _ p
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add ha ha)
    (negligible_ofReal_add slack_small slack_small))
  filter_upwards [Filter.eventually_ge_atTop 7] with n hn
  apply ENNReal.ofReal_le_ofReal
  rw [add_halves]
  exact comparison n _ _ hn


open Correction.Affine.Rigidity.Public (verify verified validation)
open PublicRelation.System (complete complete_gates)
open IntervalCover.Circuit.Gates.Validation (checkPoly check_eval deterministic)

def forecast (f : Guess k) (b : Bool) (v : View k) :=
  if verify k f v then low k (noise k j (f v) (raw k v)) else b

noncomputable def budget (B : Polynomial ℕ) :=
  checkPoly B + PublicRelation.System.cost B + 1

theorem forecast_gates (f : Guess k) (b : Bool) (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    Builds (Circuit.wires k) {forecast k j f b} ((budget B).eval k) := by
  have hw : 0 < W := by unfold width scale; positivity
  have hv : Builds (Circuit.wires k) {verify k f} ((checkPoly B).eval k) := by
    rw [check_eval]
    exact deterministic (native k) pub (show modulus k = 2^W by unfold modulus; rfl) E hf
  have hp := IntervalCover.Circuit.Gates.Elimination.odd_bit hw
    (complete_gates k f B hf (Sum.inr (Sum.inr j)))
  have h := combine hv hp (fun v x ↦ if v then x else b)
  unfold forecast
  simpa only [low,noise,complete,PublicRelation.System.extend,liftGuess,
    Sum.elim_inr,PublicRelation.System.remVec,one_smul,Function.comp_apply,Pi.sub_apply,
    budget,Polynomial.eval_add,Polynomial.eval_one] using! h

theorem tally (f : Guess k) :
    2 * wins k f + 1 ≤ rate k j (forecast k j f false) + rate k j (forecast k j f true) +
      verified k f := by
  rw [verified,expectation_congr_evalDist (real_normalized _ _ _ _),mean_score,rate,rate,
    Span.bind_E,← expectation_const_mul]
  conv_lhs => rhs; rw [← expectation_const ($ᵗ Secret k) (1:ℝ)]
  rw [← expectation_add,← expectation_add,← expectation_add]
  apply Span.mono_E
  intro s
  rw [rateAt,rateAt,score,chance,← RandomCheck.indicator,expectation_map,Span.bind_E,
    ← expectation_const_mul]
  conv_lhs => rhs; rw [← expectation_const (freshKey s) (1:ℝ)]
  rw [← expectation_add,← expectation_add,← expectation_add]
  simp only [expectation_pure]
  unfold expectation
  apply Finset.sum_le_sum
  intro X _
  by_cases hx : X ∈ support (freshKey s)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    simp only [right,forecast,raw,readView_storeTranscript]
    by_cases h : f (save X) = s
    · have hv : verify k f (save X) = true := by
        simpa only [verify,readView_storeTranscript,h] using valid k s X hx
      norm_num [h,hv]
    rw [ite_eq_right h]
    cases verify k f (save X) <;> cases low k (noise k j s X) <;>
      cases low k (noise k j (f (save X)) X) <;> norm_num
  simp [probOutput_eq_zero_of_not_mem_support hx]

theorem recover_le (hk : 2 ≤ k) (F : ∀ n, Guess n) :
    wins k (F k) ≤ |2 * rate k j (forecast k j (F k) false) - 1| +
      |2 * rate k j (forecast k j (F k) true) - 1| + (1/2:ℝ)^k := by
  have h (b) := le_abs_self (2 * rate k j (forecast k j (F k) b) - 1)
  have hp (b) := abs_nonneg (2 * rate k j (forecast k j (F k) b) - 1)
  linarith only [h true,h false,hp true,hp false,tally k j (F k),(validation k hk F).2]

theorem oneWay_iff_bit (J : ∀ n, Fin (publicSamples n)) : OneWay ↔ Unbiased J := by
  refine ⟨unbiased_of_oneWay J,?_⟩
  intro h B F hf
  have hh (b : Bool) := h (budget B) (fun n ↦ forecast n (J n) (F n) b)
    (fun n ↦ forecast_gates n (J n) (F n) b B (hf n))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add (hh false) (hh true)) DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact ENNReal.ofReal_le_ofReal (recover_le n _ hn F)

theorem circular_iff_bit (hl : Hard dimension) (J : ∀ n, Fin (publicSamples n)) :
    Circular ↔ Unbiased J :=
  (circular_iff_oneWay hl).trans (oneWay_iff_bit J)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.SingleError

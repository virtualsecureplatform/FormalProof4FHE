import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationSystem

/-! # Excluding nontrivial multiples of the public witness -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Rigidity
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

def small (a x : R) := (centeredRepr (a*x)).natAbs ≤ E

theorem gap (hk : 3 ≤ k) (a : R) (ha : 2 ≤ (centeredRepr a).natAbs) :
    ∃ h : R, (centeredRepr h).natAbs ≤ E + 1 ∧
      2 * E < (centeredRepr (a*h)).natAbs := by
  let m := (centeredRepr a).natAbs
  by_cases hm : 2 * E < m
  · refine ⟨1,?_,by simpa only [mul_one] using hm⟩
    simpa using (centeredRepr_natCast_natAbs_le (q := modulus k) 1).trans
      (show 1 ≤ E+1 by omega)
  let t := 2 * E / m + 1
  have hq : 8 * E < modulus k := by
    rw [← radius_eq k (by omega)]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide : 8 < 2^4)
      (Nat.pow_le_pow_right (by decide) (by unfold scale; omega)))
      (by unfold wideRadius GSWOneCircular.weight radius; positivity)
  have hm' : 2 ≤ m := ha
  have hmul : m * (2*E/m) ≤ 2*E := Nat.mul_div_le _ _
  have ht : t ≤ E+1 := by
    have h := (Nat.mul_le_mul_right (2*E/m) hm').trans hmul
    unfold t
    omega
  have hmt : m*t ≤ 4*E := by unfold t; rw [mul_add,mul_one]; omega
  refine ⟨t,(centeredRepr_natCast_natAbs_le _).trans ht,?_⟩
  have he : a * (t : R) = ((centeredRepr a * (t:ℤ) : ℤ) : R) := by
    rw [Int.cast_mul,Int.cast_natCast,← centeredRepr_intCast]
  rw [he,centeredRepr_intCast_eq_of_natAbs_le _ (b := 4*E)
    (by simpa only [Int.natAbs_mul,Int.natAbs_natCast] using hmt) (by omega),
    Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.lt_mul_div_succ _ (by omega : 0 < m)

theorem disjoint (a h x : R) (hh : 2 * E < (centeredRepr (a*h)).natAbs)
    (hx : small k a x) : ¬small k a (h+x) := by
  intro he
  have hb := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add he hx)
  rw [mul_add,add_sub_cancel_right] at hb
  omega


theorem single_bound (hk : 3 ≤ k) (a : R) (ha : 2 ≤ (centeredRepr a).natAbs) :
    Pr[small k a | fresh k].toReal ≤ 7/8 := by
  obtain ⟨h,hh,hgap⟩ := gap k hk a ha
  let D : R → Bool := fun x ↦ decide (small k a x)
  have ht := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_map_le D _ _).trans (UniformInterval.sample_shift_le_centered
      (modulus k) E (retries k) h))
  simp only [D,probOutput_map,decide_eq_true_eq,probEvent_map] at ht
  rw [← fresh] at ht
  have hz : Pr[fun x ↦ small k a (h+x) | fresh k] ≤ Pr[fun x ↦ ¬small k a x | fresh k] :=
    probEvent_mono fun x _ he hx ↦ disjoint k a h x hgap hx he
  have hc := probEvent_compl (fresh k) (small k a)
  rw [show Pr[⊥ | fresh k] = 0 from UniformInterval.sample_total _ _ _,tsub_zero] at hc
  have hb := congrArg ENNReal.toReal hc
  rw [ENNReal.toReal_add probEvent_ne_top probEvent_ne_top,ENNReal.toReal_one] at hb
  have he : (1:ℝ) ≤ E := by
    exact_mod_cast (show 1 ≤ E from Nat.succ_le_of_lt
      (by unfold wideRadius GSWOneCircular.weight radius; positivity))
  have hr : ((centeredRepr h).natAbs:ℝ)/(2*(E:ℝ)+1) ≤ 2/3 := by
    rw [div_le_iff₀ (by positivity)]
    have hu : ((centeredRepr h).natAbs:ℝ) ≤ (E:ℝ)+1 := by exact_mod_cast hh
    linarith
  have hp : (1/2:ℝ)^retries k ≤ (1/2:ℝ)^5 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold retries scale; nlinarith)
  linarith only [hr,hp,hb,(abs_le.mp ht).1,ENNReal.toReal_mono probEvent_ne_top hz]

local notation "err" => ProbComp.sampleIID M (fresh k)

def scaledSmall (a : R) (e : Body k) := ∀ j : Fin P, small k a (e (row j))

theorem product_bound (hk : 3 ≤ k) (a : R) (ha : 2 ≤ (centeredRepr a).natAbs) :
    Pr[scaledSmall k a | err].toReal ≤ (7/8:ℝ)^P := by
  let p := fun i : Fin M ↦ fun x : R ↦ i ∈ Set.range row → small k a x
  have h : Pr[scaledSmall k a | err] ≤ Pr[fun e ↦ ∀ i, p i (e i) | err] := by
    apply probEvent_mono
    rintro e _ he i ⟨j,rfl⟩
    exact he j
  rw [ProbComp.sampleIID,FiniteProduct.probEvent_fin_mOfFn_forall M (fun _ ↦ fresh k) p] at h
  have hi : Function.Injective row := by
    intro i j h
    have he := congrArg Fin.val h
    exact Fin.ext he
  have ht := h.trans (Finset.prod_le_prod_of_subset_of_le_one
    (Finset.subset_univ (Finset.univ.image row)) (fun _ _ _ ↦ probEvent_le_one))
  rw [Finset.prod_image hi.injOn] at ht
  have he (j : Fin P) : p (row j) = small k a := by
    funext x
    exact propext ⟨fun h ↦ h ⟨j,rfl⟩,fun h _ ↦ h⟩
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at ht
  have hz := ENNReal.toReal_mono (ENNReal.pow_ne_top probEvent_ne_top) ht
  rw [ENNReal.toReal_pow] at hz
  exact hz.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg (single_bound k hk a ha) _)


theorem room (hk : 3 ≤ k) :
    (modulus k:ℝ) * (7/8:ℝ)^P ≤ (1/2:ℝ)^k := by
  let d := scale k ^ 2
  have hd : k ≤ d := by unfold d scale; nlinarith
  have hn : 16 ≤ N := by
    have h : 2 * 4^5 ≤ 2 * scale k ^ 5 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by unfold scale; omega) _)
    simp only [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
    omega
  have hp : 6 * (d+k) ≤ P := by
    unfold publicSamples GSWQuadraticPreimageParameters.growth
    change 6*(d+k) ≤ (N+1)*d+2*k+1
    nlinarith
  have hb : (7/8:ℝ)^P ≤ (1/2:ℝ)^(d+k) := by
    refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num) hp).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (modulus k:ℝ))).trans ?_
  rw [pow_add,← mul_assoc,modulus,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  norm_num

noncomputable def excess (e : Body k) :=
  ∑ a : R, if 2 ≤ (centeredRepr a).natAbs ∧ scaledSmall k a e then (1:ℝ) else 0

theorem excess_bound (hk : 3 ≤ k) :
    expectation err (excess k) ≤ (1/2:ℝ)^k := by
  unfold excess expectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ _ : R, (7/8:ℝ)^P) (Finset.sum_le_sum fun a _ ↦ ?_) ?_
  · by_cases ha : 2 ≤ (centeredRepr a).natAbs
    · have ht := product_bound k hk a ha
      rw [probEvent_eq_sum_fintype_ite,ENNReal.toReal_sum] at ht
      · simpa only [ha,true_and,mul_ite,mul_one,mul_zero,apply_ite ENNReal.toReal,
          ENNReal.toReal_zero] using ht
      intro x _
      split <;> simp [probOutput_ne_top]
    simp only [ha,false_and,ite_false,mul_zero,Finset.sum_const_zero]
    positivity
  simpa only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] using room k hk


def canonical (s : Secret k) : PairVec k := (1,binaryEmbed s)

def exceptional (s : Secret k) (X : Batch k) :=
  ∃ w, accepts k X w ∧ w ≠ canonical k s ∧ w ≠ -canonical k s

theorem exceptional_cost (s : Secret k) (A : Mask k) (e : Body k) :
    (if exceptional k s (keyData k s A e) then (1:ℝ) else 0) ≤
      charge k e A + excess k e := by
  have hc (w : PairVec k) : 0 ≤
      if w.2 ≠ 0 ∧ near k w.2 (w.1 • e) A then (1:ℝ) else 0 := by split <;> norm_num
  have hd (a : R) : 0 ≤
      if 2 ≤ (centeredRepr a).natAbs ∧ scaledSmall k a e then (1:ℝ) else 0 := by
    split <;> norm_num
  have hcn : 0 ≤ charge k e A := Finset.sum_nonneg fun w _ ↦ hc w
  have hdn : 0 ≤ excess k e := Finset.sum_nonneg fun a _ ↦ hd a
  split
  next h =>
    obtain ⟨⟨a,x⟩,hw,hp,hm⟩ := h
    have he := expands k s A e (a,x) hw
    change near k (a • binaryEmbed s - x) (a • e) A at he
    by_cases hz : a • binaryEmbed s - x = 0
    · rw [hz] at he
      have hr : scaledSmall k a e := by
        intro j
        simpa only [Function.comp_apply,zero_vecMul,zero_add,Pi.smul_apply,smul_eq_mul,small]
          using he j
      have ha : 2 ≤ (centeredRepr a).natAbs := by
        by_contra! hn
        have hor : a = 0 ∨ a = 1 ∨ a = -1 := by
          rw [centeredRepr_intCast a]
          rcases (show centeredRepr a = 0 ∨ centeredRepr a = 1 ∨ centeredRepr a = -1 by omega)
            with h|h|h <;> simp [h]
        have ht := (sub_eq_zero.mp hz).symm
        have hw' := hw.1
        rcases hor with h|h|h
        · exact hw' (by simp [ht,h])
        · exact hp (by simp [ht,h,canonical])
        exact hm (by simp [ht,h,canonical])
      apply le_add_of_nonneg_of_le hcn
      unfold excess
      refine le_trans ?_ (Finset.single_le_sum (fun t _ ↦ hd t) (Finset.mem_univ a))
      rw [ite_eq_left ⟨ha,hr⟩]
    apply le_add_of_le_of_nonneg _ hdn
    unfold charge
    refine le_trans ?_ (Finset.single_le_sum (fun t _ ↦ hc t)
      (Finset.mem_univ (a,a • binaryEmbed s - x)))
    rw [ite_eq_left ⟨hz,he⟩]
  exact add_nonneg hcn hdn


local notation "freshKey" => fixedRealView (p := P) (native k) (fresh k)

theorem exceptional_bound (hk : 3 ≤ k) (s : Secret k) :
    (expectation (freshKey s) fun X ↦ if exceptional k s X then (1:ℝ) else 0) ≤
      (1/2:ℝ)^k + (1/2:ℝ)^k := by
  simp only [fixedRealView,GSWBinaryRandomization.realView,Span.bind_E,expectation_pure]
  rw [Correction.Affine.Rigidity.Public.swap]
  refine le_trans ?_ (add_le_add le_rfl (excess_bound k hk))
  conv_rhs => lhs; rw [← expectation_const err ((1/2:ℝ)^k)]
  rw [← expectation_add]
  apply Span.mono_E
  intro e
  have hb : expectation ($ᵗ Mask k) (charge k e) ≤ (1/2:ℝ)^k := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    exact charge_bound k hk e
  refine le_trans ?_ (add_le_add hb le_rfl)
  conv_rhs => rhs; rw [← expectation_const ($ᵗ Mask k) (excess k e)]
  rw [← expectation_add]
  apply Span.mono_E
  intro A
  exact exceptional_cost k s A e

open PublicRelation.System

def planted (s : Secret k) (X : Batch k) := System.extend k X (canonical k s)

theorem planted_valid (s : Secret k) (X : Batch k) (hx : X ∈ support (freshKey s)) :
    validVec k X (planted k s X) := by
  have h : accepts k X (canonical k s) := by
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
    simpa only [canonical,StoredParity.center,Function.comp_apply,one_smul,Pi.sub_apply,
      Pi.add_apply,hz,add_zero] using hv (row j)
  have hr : raw k (save X) = X := by simp only [raw,readView_storeTranscript]
  have hh := valid_complete k (fun _ ↦ s) (save X) (by rw [hr]; exact h)
  unfold complete at hh
  rw [hr] at hh
  exact hh

theorem sign_valid (X : Batch k) (y : System.Vec k) (h : validVec k X y) :
    validVec k X (-y) := by
  refine ⟨neg_ne_zero.mpr h.1,fun i ↦ ?_,?_⟩
  · rw [Pi.neg_apply,centeredRepr_natAbs_neg]
    exact h.2.1 i
  rw [Matrix.mulVec_neg,h.2.2,neg_zero]

theorem determined (X : Batch k) (y z : System.Vec k) (hy : validVec k X y)
    (hz : validVec k X z) (he : headPair k y = headPair k z) : y = z := by
  have ht := (System.kernel_iff k X y).mp hy.2.2
  rw [he,(System.kernel_iff k X z).mp hz.2.2] at ht
  funext i
  rcases i with _|i|i
  · exact congrArg Prod.fst he
  · exact congrFun (congrArg Prod.snd he) i
  exact congrFun ht.symm i

def uniqueSigns (s : Secret k) (X : Batch k) :=
  ∀ y, validVec k X y ↔ y = planted k s X ∨ y = -planted k s X

theorem rigid (s : Secret k) (X : Batch k) (hx : X ∈ support (freshKey s))
    (he : ¬exceptional k s X) : uniqueSigns k s X := by
  have hp := planted_valid k s X hx
  have hm := sign_valid k X _ hp
  intro y
  constructor
  · intro hy
    have ht := System.project k X y hy
    by_cases h : headPair k y = canonical k s
    · exact Or.inl (determined k X y _ hy hp h)
    have hn : headPair k y = -canonical k s := by
      by_contra hh
      exact he ⟨_,ht,h,hh⟩
    exact Or.inr (determined k X y _ hy hm hn)
  rintro (rfl|rfl)
  · exact hp
  exact hm

theorem unique_bound (hk : 3 ≤ k) (s : Secret k) :
    (expectation (freshKey s) fun X ↦ if ¬uniqueSigns k s X then (1:ℝ) else 0) ≤
      (1/2:ℝ)^k + (1/2:ℝ)^k := by
  apply le_trans _ (exceptional_bound k hk s)
  unfold expectation
  apply Finset.sum_le_sum
  intro X _
  by_cases hx : X ∈ support (freshKey s)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    by_cases h : exceptional k s X
    · rw [ite_eq_left h]
      split <;> norm_num
    simp [rigid k s X hx h,h]
  simp [probOutput_eq_zero_of_not_mem_support hx]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Rigidity

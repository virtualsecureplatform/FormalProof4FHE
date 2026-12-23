import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationRigidity

/-! # Reading the public error parities from a short relation -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.ErrorBits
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

open PublicRelation.System
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)


def parity : R →+* ZMod 2 :=
  ZMod.castHom (show 2 ∣ modulus k by
    unfold modulus
    exact dvd_pow_self _ (by unfold scale; positivity)) _

def masks (A : Mask k) : Seed (modulus k) pub N := fun j i ↦ A i (row j)

def unitVec (i : Fin N) : Fin N → R := Pi.single i 1

def recover (X : Batch k) (r : Fin pub → R) : Secret k := fun i ↦
  decide ((Lift.liftVector (masks k X.1) (unitVec k i) ⬝ᵥ (X.2 ∘ row - r)).val % 2 = 1)

theorem parity_val (x : R) : (parity k x).val = x.val % 2 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.val_natCast]

theorem depends (X Y : Batch k) (u v : Fin pub → R) (ha : X.1 = Y.1)
    (hb : ∀ j, X.2 (row j) = Y.2 (row j)) (he : ∀ j, parity k (u j) = parity k (v j)) :
    recover k X u = recover k Y v := by
  funext i
  simp only [recover,ha,← parity_val,dotProduct,map_sum,map_mul,Pi.sub_apply,
    Function.comp_apply,map_sub,hb,he]

theorem correct (s : Secret k) (X : Batch k) (r : Fin pub → R)
    (hc : Tensor.Difference.coversAll (masks k X.1))
    (he : ∀ j, parity k (r j) = parity k (remVec k X (Rigidity.canonical k s) j)) :
    recover k X r = s := by
  rw [depends k X X r _ rfl (fun _ ↦ rfl) he]
  have h : X.2 ∘ row - remVec k X (Rigidity.canonical k s) =
      Matrix.of (masks k X.1) *ᵥ binaryEmbed s := by
    funext j
    simp only [remVec,Rigidity.canonical,one_smul,Pi.sub_apply,Function.comp_apply,
      sub_sub_cancel,vecMul,mulVec,masks,Matrix.of_apply]
    exact dotProduct_comm _ _
  funext i
  unfold recover
  rw [h,dotProduct_mulVec,Lift.liftVector_eq _ hc
    (show modulus k = 2^W by unfold modulus; rfl) (by unfold width scale; positivity),
    unitVec,single_dotProduct,one_mul,← parity_val]
  cases hs : s i <;> simp [binaryEmbed,hs]
  decide

theorem reads_tail (s : Secret k) (X : Batch k) (y : System.Vec k)
    (hc : Tensor.Difference.coversAll (masks k X.1)) (hu : Rigidity.uniqueSigns k s X)
    (hy : validVec k X y) : recover k X (tailVec k y) = s := by
  apply correct k s X _ hc
  intro j
  rcases (hu y).mp hy with rfl|rfl
  · rfl
  change parity k (-remVec k X (Rigidity.canonical k s) j) = _
  rw [map_neg,ZMod.neg_eq_self_mod_two]


local notation "HType" => Seed (modulus k) pub N

theorem uniform (F : HType → ℝ) :
    (𝔼 A : Mask k, F (masks k A)) = 𝔼 H, F H := by
  have hi : Function.Injective row := by
    intro i j h
    have he := congrArg Fin.val h
    exact Fin.ext he
  have ht (H : HType) : (𝔼 A, F (masks k A + H)) = 𝔼 A, F (masks k A) := by
    let D : Mask k := Matrix.of fun i ↦ Function.extend row (fun j ↦ H j i) 0
    refine Fintype.expect_equiv (Equiv.addRight D) _ _ fun A ↦ ?_
    congr 1
    funext j i
    simp [masks,D,hi.extend_apply]
  have ha : (𝔼 A, F (masks k A)) = 𝔼 H, 𝔼 A, F (masks k A + H) := by
    simp only [ht,Finset.expect_const Finset.univ_nonempty]
  rw [ha,Finset.expect_comm]
  have hb (A : Mask k) : (𝔼 H, F (masks k A + H)) = 𝔼 H, F H :=
    Fintype.expect_equiv (Equiv.addLeft (masks k A)) _ _ fun _ ↦ rfl
  simp only [hb,Finset.expect_const Finset.univ_nonempty]

theorem coverage (s : Secret k) :
    (expectation (freshKey s) fun X ↦
      if ¬Tensor.Difference.coversAll (masks k X.1) then (1:ℝ) else 0) ≤ (1/2:ℝ)^k := by
  let bad := fun H : HType ↦ ¬Tensor.Difference.coversAll H
  have hb : Pr[bad | $ᵗ HType].toReal ≤ Real.sqrt ((modulus k:ℝ)^N / 2^pub) := by
    simpa only [Correction.Affine.Rigidity.Public.Rows.Projection.Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using
      Tensor.Difference.failure bad (fun _ h hn ↦ hn h)
  have he : Pr[bad | $ᵗ HType].toReal =
      expectation ($ᵗ HType) (fun H ↦ if bad H then (1:ℝ) else 0) := by
    rw [probEvent_eq_sum_fintype_ite,ENNReal.toReal_sum]
    · unfold expectation
      apply Finset.sum_congr rfl
      intro H _
      by_cases hh : bad H <;> simp [hh]
    intro H _
    split
    · exact probOutput_ne_top
    exact ENNReal.zero_ne_top
  rw [he] at hb
  simp only [fixedRealView,GSWBinaryRandomization.realView,Span.bind_E,expectation_pure]
  have he' (A : Mask k) : expectation (ProbComp.sampleIID M (fresh k))
      (fun _ ↦ if bad (masks k A) then (1:ℝ) else 0) =
      (if bad (masks k A) then (1:ℝ) else 0) := expectation_const _ _
  change (expectation ($ᵗ Mask k) fun A ↦ expectation (ProbComp.sampleIID M (fresh k))
      (fun _ ↦ if bad (masks k A) then (1:ℝ) else 0)) ≤ _
  simp_rw [he']
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    uniform k (fun H ↦ if bad H then (1:ℝ) else 0)]
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card] at hb
  apply hb.trans
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow,one_pow,div_pow,one_pow,← pow_mul,Nat.mul_comm k 2]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  have hh : modulus k ^ N * 2^(2*k) ≤ 2 ^ pub :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold modulus; positivity :
      0 < modulus k) (Nat.le_succ N))).trans (masking_cardinality_margin k)
  exact_mod_cast hh


variable (G : Algorithm k)
def readTail : Guess k := fun v ↦ recover k (raw k v) (tailVec k (G v))

noncomputable def gateCount (B : Polynomial ℕ) :=
  let n := Tangent.Clique.Direct.Flip.Original.size
  let w := (Polynomial.X+1)^2
  let m := (n+1)*w + 2*Polynomial.X + 1
  let r := m+m
  let u := w*(4*w+2)
  let v := w*(2*u)
  let mul := fun a b ↦ w*(w*(a+(b+v)+1)+u)
  let rem := fun d ↦ 0+(d*(mul 0 0+u)+v)+u
  let c := n*(mul (rem r) 0+u)
  let inv := w*(1*w*(0+mul (0+(c+v)+u) 0+u))
  let b := mul (mul (rem n) inv) (rem r)
  let sel := r*(w*(c+r*(c+1+1)+1+b+1)+u)
  let g := (r*n)*w*(0+v) + n*(r*n*w*(0+sel+u))
  let t := n*(mul g 0+u)
  m*(mul (t+(t+v)+u) (0+(B+v)+u)+u)

set_option maxHeartbeats 1000000 in
theorem read_gates (B : Polynomial ℕ) (hg : FitsAll k G (B.eval k)) :
    Fits k (readTail k G) ((gateCount B).eval k) := by
  have he : (gateCount B).eval k =
      dotCost pub W (liftCost pub N W 0) (0+(B.eval k+scaleCost W)+adder W) := by
    simp only [gateCount,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X,
      Tangent.Clique.Direct.Flip.Original.size_eq]
    rfl
  rw [he]
  have hx : BatchSize (Circuit.wires k) W (raw k) 0 := by
    constructor
    · intro i l
      apply Builds.wires
      rintro _ ⟨u,rfl⟩
      exact ⟨_,⟨(some i,l,u),rfl⟩,rfl⟩
    intro l
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨(none,l,u),rfl⟩,rfl⟩
  have hw : 0 < W := by unfold width scale; positivity
  have hq : modulus k = 2^W := by unfold modulus; rfl
  intro i
  have hl := lift_gates hq hw (fun x ↦ masks k (raw k x).1)
    (fun j l ↦ hx.mask l (row j)) (fun _ ↦ unitVec k i) (fun _ ↦ constant _)
  have hr (j : Fin pub) := plus hq (hx.body (row j))
    (negate hq (hg (Sum.inr (Sum.inr j))))
  simp only [readTail,recover,dotProduct,Pi.sub_apply,Function.comp_apply,tailVec,sub_eq_add_neg]
  exact odd_bit hw (dot hq hl hr)

theorem read_bound (hk : 3 ≤ k) :
    System.success k G ≤ wins k (readTail k G) +
      ((1/2:ℝ)^k + ((1/2:ℝ)^k + (1/2:ℝ)^k)) := by
  rw [System.success,expectation_congr_evalDist (real_normalized _ _ _ _),mean_score,Span.bind_E]
  conv_rhs => rhs; rw [← expectation_const ($ᵗ Secret k)
    ((1/2:ℝ)^k + ((1/2:ℝ)^k + (1/2:ℝ)^k))]
  rw [← expectation_add]
  apply Span.mono_E
  intro s
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (coverage k s) (Rigidity.unique_bound k hk s)))
  rw [score,chance,← RandomCheck.indicator,expectation_map,Span.bind_E,
    ← expectation_add,← expectation_add]
  apply Span.mono_E
  intro X
  simp only [expectation_pure,readTail,raw,readView_storeTranscript]
  by_cases hc : Tensor.Difference.coversAll (masks k X.1)
  · by_cases hu : Rigidity.uniqueSigns k s X
    · by_cases hy : validVec k X (G (save X))
      · simp [hc,hu,hy,reads_tail k s X _ hc hu hy]
      simp only [ite_eq_right hy]
      split_ifs <;> norm_num
    split_ifs <;> norm_num
  split_ifs <;> norm_num


open Correction.Affine Correction.Affine.Digits

def PublicParity :=
  ∀ X Y : Batch k, X.1 = Y.1 → (∀ i, X.2 (row i) = Y.2 (row i)) →
    ∀ i, parity k (tailVec k (G (save X)) i) = parity k (tailVec k (G (save Y)) i)

theorem public_parity_cover (h : PublicParity k G) :
    BinaryAuxiliary.Covers k {0} (readTail k G) := by
  intro x s
  have he (i : Fin pub) : cross k s (row i) = 0 := inactive k s _ (public_untouched k i)
  have hb (i : Fin pub) : (x+(0,cross k s)).2 (row i) =
      (x+(0,(applyShift k 0 s).2)).2 (row i) := by simp [applyShift,he]
  refine ⟨0,Finset.mem_singleton_self _,by simp [applyShift],?_⟩
  simp only [readTail,raw,readView_storeTranscript]
  exact depends k _ _ _ _ rfl hb (h _ _ rfl hb)

/-- The support of all other coefficients may use every control body. -/
theorem public_parity_secure (hl : Hard dimension) (B : Polynomial ℕ) (F : ∀ j, Algorithm j)
    (hg : ∀ j, FitsAll j (F j) (B.eval j)) (hp : ∀ j, PublicParity j (F j)) :
    negligible (fun j ↦ ENNReal.ofReal (System.success j (F j))) := by
  have hh := BinaryAuxiliary.original (fun j ↦ readTail j (F j)) (fun _ ↦ {0}) 1 hl
    (P := gateCount B) (fun j ↦ read_gates j _ B (hg j))
    (fun j ↦ public_parity_cover j _ (hp j)) (by simp)
  have he := DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hh
    (negligible_ofReal_add he (negligible_ofReal_add he he)))
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  exact ENNReal.ofReal_le_ofReal (read_bound j _ hj)

/-- Only the low bit of each residual estimate is scored. The other output
coordinates are ignored and may be filled with zeros. -/
def matchesErrors (s : Secret k) (X : Batch k) :=
  ∀ j, parity k (tailVec k (G (save X)) j) =
    parity k (remVec k X (Rigidity.canonical k s) j)

noncomputable def prediction :=
  expectation ($ᵗ Secret k) fun s ↦ expectation (freshKey s) fun X ↦
    if matchesErrors k G s X then (1:ℝ) else 0

theorem prediction_upper :
    prediction k G ≤ wins k (readTail k G) + (1/2:ℝ)^k := by
  rw [prediction,mean_score]
  conv_rhs => rhs; rw [← expectation_const ($ᵗ Secret k) ((1/2:ℝ)^k)]
  rw [← expectation_add]
  apply Span.mono_E
  intro s
  refine le_trans ?_ (add_le_add le_rfl (coverage k s))
  rw [score,chance,← RandomCheck.indicator,expectation_map,← expectation_add]
  apply Span.mono_E
  intro X
  simp only [readTail,raw,readView_storeTranscript]
  by_cases h : matchesErrors k G s X
  · by_cases hc : Tensor.Difference.coversAll (masks k X.1)
    · simp [h,hc,correct k s X _ hc h]
    split_ifs <;> norm_num
  split_ifs <;> norm_num

theorem prediction_lower (f : Guess k) :
    wins k f ≤ prediction k (complete k f) := by
  rw [prediction,mean_score]
  apply Span.mono_E
  intro s
  rw [score,chance,← RandomCheck.indicator,expectation_map]
  apply Span.mono_E
  intro X
  split
  next h =>
    have he : matchesErrors k (complete k f) s X := by
      intro j
      simp only [complete,tailVec,raw,readView_storeTranscript,System.extend,Sum.elim_inr,
        liftGuess,h,Rigidity.canonical]
    rw [ite_eq_left he]
  split <;> norm_num

def ErrorHard : Prop :=
  ∀ (B : Polynomial ℕ) (F : ∀ j, Algorithm j), (∀ j, FitsAll j (F j) (B.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (prediction j (F j)))

theorem oneWay_iff_errors : OneWay ↔ ErrorHard := by
  constructor
  · intro h B F hf
    have hr := h (gateCount B) (fun j ↦ readTail j (F j)) (fun j ↦ read_gates j _ B (hf j))
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (prediction_upper j _))
      (negligible_ofReal_add hr DiscreteGaussianTail.half_pow_negligible)
  intro h B F hf
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (prediction_lower j (F j)))
    (h (System.cost B) (fun j ↦ complete j (F j)) (fun j ↦ complete_gates j _ B (hf j)))

theorem circular_iff_errors (hl : Hard dimension) : Circular ↔ ErrorHard :=
  (circular_iff_oneWay hl).trans oneWay_iff_errors

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.ErrorBits

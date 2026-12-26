import FormalProof4FHE.LWE.GSWOneCircularNativeLiftGates

/-! # A security bound from the distances between possible secrets -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLift
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open Amplify (swapE pure_flag)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## Both error terms fit the genuine interval -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "J" => atRoot k
local notation "U" => padding k
local notation "B" => radius (atRoot k)
local notation "ok" => atRoot k ≤ k
local notation "Wgt" => GSWOneCircular.weight k

def first := U+N*U
def second := U*(B+N*B)
noncomputable def toll (f : ℕ → ℕ) := Reduction.loss M (wideRadius k) (retries k) (f k)

theorem first_le : first k ≤ second k := by
  have hp : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by unfold radius; positivity)
  calc
    _ = U*(1+N*1) := by unfold first; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add hp (Nat.mul_le_mul_left _ hp))

theorem shift_le (hk : ok) : U*B ≤ Wgt := by
  have hw : scale J ^ 2 ≤ scale k ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_succ hk) 2
  have hs : 2*scale k + scale J ≤ scale J ^ 2 := by
    have ht := square_bound k
    unfold scale
    nlinarith
  unfold padding width radius GSWOneCircular.weight
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem second_le (hk : ok) : second k ≤ (N+1) * (narrowPrecision k + Wgt) := by
  have hx := shift_le k hk
  rw [second,show U*(B+N*B) = (N+1)*(U*B) by ring]
  exact Nat.mul_le_mul_left _ (hx.trans (Nat.le_add_left _ _))

theorem toll_small (f : ℕ → ℕ) (hf : ∀ i, f i ≤ second i) :
    negligible (fun i ↦ ENNReal.ofReal (toll i f)) := by
  let p i := if atRoot i ≤ i then f i else 0
  have hx (i : ℕ) : p i ≤ (size.eval i+1)*(narrowPrecision i + GSWOneCircular.weight i) := by
    rw [size_eq]
    unfold p
    split
    · exact (hf i).trans (second_le i (by assumption))
    exact Nat.zero_le _
  refine negligible_of_eventuallyLE ?_ (Mask.Transport.Flood.loss_negligible p size hx)
  filter_upwards [smaller] with i hi
  simp only [toll,p,ite_eq_left hi,le_refl]

end

/-! ## Averaging the distance cost across arbitrary labels -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "J" => atRoot k
local notation "D" => dimension (atRoot k)
local notation "U" => padding k
local notation "B" => radius (atRoot k)
local notation "V" => modulus (atRoot k)
local notation "W" => width k
local notation "w" => width (atRoot k)
local notation "ok" => atRoot k ≤ k
local notation "Inputs" => batch (modulus k) (dimension k) (count k) (width k)
local notation "K" => Bits (dimension k)
local notation "Test" => BatchTranscript (ZMod (modulus k)) (dimension k) (count k) → Bool
local notation "adv" F:arg s:arg => NativeSpread.cost (fresh k) F (binaryEmbed s)

noncomputable def fee (δ : ℝ) := toll k first + (2 * N * δ + toll k second)

theorem fee_small {δ : ℕ → ℝ} (h : negligible (fun i ↦ ENNReal.ofReal (δ i))) :
    negligible (fun i ↦ ENNReal.ofReal (fee i (δ i))) := by
  have hs : negligible (fun i ↦ ENNReal.ofReal (2 * (dimension i:ℝ) * δ i)) := by
    simpa only [Polynomial.eval_mul,Polynomial.eval_ofNat,size_eq,Nat.cast_mul,Nat.cast_ofNat]
      using scaled (2 * size) h
  exact negligible_ofReal_add (toll_small first first_le)
    (negligible_ofReal_add hs (toll_small second (fun _ ↦ le_rfl)))

noncomputable def cap (c : ℕ) (J' : Polynomial ℕ) (δ : ℝ) :=
  (N+1:ℝ) * Real.sqrt (((J'.eval k : ℕ):ℝ) * (c * δ))

theorem cap_small (c : ℕ) (J' : Polynomial ℕ) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (h : negligible (fun i ↦ ENNReal.ofReal (δ i))) :
    negligible (fun i ↦ ENNReal.ofReal (cap i c J' (δ i))) := by
  have hs := scaled J' (scaled (Polynomial.C c) h)
  simp only [Polynomial.eval_C] at hs
  have hr : negligible (fun i ↦ ENNReal.ofReal
      (Real.sqrt (((J'.eval i : ℕ):ℝ) * (c * δ i)))) := by
    apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
    refine negligible_of_le ?_ hs
    intro i
    have := hδ i
    rw [Real.sq_sqrt (by positivity)]
  simpa only [Polynomial.eval_add,Polynomial.eval_one,size_eq,Nat.cast_add,Nat.cast_one,cap]
    using scaled (size+1) hr

theorem finite_native {r : ℕ} {I : Type} [Fintype I] [Nonempty I] (X : I → K)
    {P : Polynomial ℕ} (hk : ok) {F : Test} (hf : Builds Inputs {F} (P.eval k))
    {δ : ℝ} (he : 0 ≤ δ)
    (hd : SmallCost V r M w (work N r M w W (P.eval k)) (medium J) δ) :
    (𝔼 i, adv F (X i)) ≤ fee k δ + NativeSpread.charge X r δ := by
  have hw : W-w+w = W := Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.succ_le_succ hk) 2)
  have hx : Builds (batch (modulus k) N M (W-w+w)) {F} (P.eval k) := by rwa [hw]
  have hm : SmallCost V r M w (work N r M w (W-w+w) (P.eval k)) (medium J) δ := by rwa [hw]
  have ht := finite X (show U = 2^(W-w) from rfl) (show V = 2^w by unfold modulus; rfl)
    (modulus_split k hk) hx r (wideRadius k) (retries k) B (medium J)
    (NativeExtend.medium_bound J) he hm
  rw [← add_assoc] at ht
  exact ht

theorem mean_charge {r : ℕ} (hr : r ≤ D) {I L : Type} [Fintype I] [Fintype L] [Nonempty L] (X : L → I → K)
    (hk : 9 ≤ k) {c : ℕ} (hc : Real.exp 1944 ≤ c) {J' : Polynomial ℕ}
    (hx : (𝔼 l, price (X l) r) ≤ J'.eval k) {δ : ℝ} (he : 0 ≤ δ) :
    (𝔼 l, NativeSpread.charge (X l) r δ) ≤ cap k c J' δ := by
  have hf := NativeShort.factor_nn N r
  have hp l := NativeShort.price_nn (X l) r
  simp only [NativeSpread.charge,← Finset.mul_expect,cap]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.le_sqrt_of_sq_le
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  have hs l := Real.sq_sqrt (mul_nonneg (hp l) (mul_nonneg hf he))
  simp_rw [hs,← Finset.expect_mul]
  exact mul_le_mul hx (mul_le_mul_of_nonneg_right ((NativeShort.factor_le k hk hr).trans hc) he)
    (mul_nonneg hf he) (by positivity)

end

/-! ## Secret-dependent labels and offsets quantified by the distance cost -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
variable (k : ℕ)
local notation "N" => dimension k
local notation "J" => atRoot k
local notation "D" => dimension (atRoot k)
local notation "Inputs" => batch (modulus k) (dimension k) (count k) (width k)
local notation "K" => Bits (dimension k)
local notation "Sample" => BatchTranscript (ZMod (modulus k)) (dimension k) (count k)
local notation "Test" => BatchTranscript (ZMod (modulus k)) (dimension k) (count k) → Bool

theorem batches (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P J' : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L I : Type) [Fintype L] [Nonempty L] [Fintype I] [Nonempty I]
        (X : L → I → Bits (dimension i)), (𝔼 l, price (X l) (dims (atRoot i))) ≤ J'.eval i →
      ∀ F : L → HelperEntropy.Observation i → Bool,
        (∀ l, Builds (HelperEntropy.signals i) {F l} (P.eval i)) →
        (𝔼 l, 𝔼 a, NativeSpread.cost (fresh i) (F l) (binaryEmbed (X l a))) ≤ ε i := by
  obtain ⟨δ,hδ,hs,h⟩ := binary_cost dims hd hl P
  obtain ⟨c,hc⟩ := exists_nat_ge (Real.exp 1944)
  refine ⟨_,negligible_ofReal_add (fee_small hs) (cap_small c J' hδ hs),?_⟩
  filter_upwards [h,smaller,eventually_ge_atTop 9] with i hi ht hu
  intro L I _ _ _ _ X hx F hf
  refine (Finset.expect_le_expect fun l _ ↦
    finite_native i (P := P) (X l) ht (hf l) (hδ i) hi).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (mean_charge i (J' := J') (hd _) X hu hc hx (hδ i))

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeHints (translated)
local notation "idealView" => GSWOneCircular.ideal (native k) N (publicSamples k)
local notation "wire" => StoredParity.Circuit.wires k

theorem pure_cost (f : View k → Bool) (z : Sample) (s : K) :
    |score (translated k s z) (fun u ↦ pure (f u)) -
      score idealView (fun u ↦ pure (f u))| =
      NativeSpread.cost (fresh k) (NativeHints.read k f z) (binaryEmbed s) := by
  rw [NativeHints.read_fixed,NativeHints.read_uniform k f z,HelperEntropy.uniform_eq,
    NativePad.avg_prod]
  rfl

theorem fix_label {I : Type} [Fintype I] (P : Polynomial ℕ) (X : I → K)
    (D' : ViewObserver k) (h : Mixture wire D' (P.eval k)) (z : Sample) :
    ∃ f : Test, Builds Inputs {f} ((queryPoly P).eval k) ∧
      (𝔼 a, |score (translated k (X a) z) D' - score idealView D'|) ≤
        𝔼 a, NativeSpread.cost (fresh k) f (binaryEmbed (X a)) := by
  obtain ⟨g,hg,hh⟩ := NativeHints.for_class D' h (fun a ↦ translated k (X a) z)
    (fun _ ↦ idealView) Finset.univ
  refine ⟨_,NativeHints.read_gates k P g hg z,?_⟩
  simp_rw [pure_cost k g z] at hh
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right hh (by positivity)

theorem stored_at (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P J' : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L I : Type) [Fintype L] [Nonempty L] [Fintype I] [Nonempty I]
        (X : L → I → Bits (dimension i)), (𝔼 l, price (X l) (dims (atRoot i))) ≤ J'.eval i →
      ∀ (z : L → HelperEntropy.Observation i) (f : L → ViewObserver i),
        (∀ l, Mixture (StoredParity.Circuit.wires i) (f l) (P.eval i)) →
        (𝔼 l, 𝔼 a, |score (translated i (X l a) (z l)) (f l) -
          score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (f l)|) ≤ ε i := by
  obtain ⟨ε,hε,ht⟩ := batches dims hd hl (queryPoly P) J'
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht] with i hi
  intro L I _ _ _ _ X hx z f hf
  choose g hg h using fun l ↦ fix_label i P (X l) (f l) (hf l) (z l)
  exact (Finset.expect_le_expect (fun l _ ↦ h l)).trans (hi L I X hx g hg)

theorem stored (hl : Hard dimension) (P J' : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L I : Type) [Fintype L] [Nonempty L] [Fintype I] [Nonempty I]
        (X : L → I → Bits (dimension i)), (𝔼 l, price (X l) (dimension (atRoot i))) ≤ J'.eval i →
      ∀ (z : L → HelperEntropy.Observation i) (f : L → ViewObserver i),
        (∀ l, Mixture (StoredParity.Circuit.wires i) (f l) (P.eval i)) →
        (𝔼 l, 𝔼 a, |score (translated i (X l a) (z l)) (f l) -
          score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (f l)|) ≤ ε i :=
  stored_at dimension (fun _ ↦ le_rfl) hl P J'

end

/-! ## A sufficient condition for the genuine stored comparison -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
variable (k : ℕ)
local notation "J" => atRoot k
local notation "D" => dimension (atRoot k)

open Worst.PublicRelation.Lifted (observe blank)
open NativeHints (translated translate_body as_message observeBody)

def DescribedAt (r : ℕ) (f : ViewObserver k) (b : ℕ) :=
  ∃ (L I : Type) (_ : Fintype L) (_ : Nonempty L) (_ : Fintype I) (_ : Nonempty I)
    (X : L × I ≃ Bits (dimension k)) (z : L → HelperEntropy.Observation k),
    (𝔼 l, price (fun a ↦ X (l,a)) r) ≤ b ∧
      ∀ l a, observe k f (X (l,a)) (X (l,a)) = score (translated k (X (l,a)) (z l)) f

abbrev Described (f : ViewObserver k) (b : ℕ) := DescribedAt k D f b

theorem secure_at (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P J' : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : ∀ᶠ i in atTop, DescribedAt i (dims (atRoot i)) (f i) (J'.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨ε,hε,ht⟩ := stored_at dims hd hl P J'
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hε hε)
  filter_upwards [ht,h] with i hi hu
  obtain ⟨L,I,_,_,_,_,X,z,hx,hz⟩ := hu
  let T (l : L) (a : I) := X (l,a)
  let u := stamp (native i) (publicSamples i) (blank i)
  have ha := hi L I T hx z (fun _ ↦ f i) (fun _ ↦ hf i)
  have hb := hi L I T hx (fun _ ↦ u) (fun _ ↦ f i) (fun _ ↦ hf i)
  let G (s : Bits (dimension i)) := observe i (f i) s s - observe i (f i) s (blank i)
  have he : (𝔼 s, G s) = 𝔼 l, 𝔼 a, G (X (l,a)) := by
    rw [← Fintype.expect_equiv X (fun p ↦ G (X p)) G (fun _ ↦ rfl),NativePad.avg_prod]
  apply ENNReal.ofReal_le_ofReal
  rw [NativeHints.advantage_eq,he]
  refine le_trans ?_ (add_le_add ha hb)
  rw [← Finset.expect_add_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun l _ ↦ ?_)
  rw [← Finset.expect_add_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun a _ ↦ ?_)
  unfold G
  rw [hz,as_message]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

theorem secure (hl : Hard dimension) (P J' : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : ∀ᶠ i in atTop, Described i (f i) (J'.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) :=
  secure_at dimension (fun _ ↦ le_rfl) hl P J' f hf h

theorem parity_groups {b d r : ℕ} (ι : NativeXor.Layout (dimension k) b d)
    {I : Type} [Fintype I] [Nonempty I] (X : NativeXor.Label ι × I ≃ Bits (dimension k))
    (he : ∀ l a, NativeXor.record ι (X (l,a)) = l) (f : ViewObserver k)
    (hf : NativeXor.Reads k ι f) {p : ℕ}
    (hp : (𝔼 l, price (fun a ↦ X (l,a)) r) ≤ p) :
    DescribedAt k r f p := by
  obtain ⟨A,t,h⟩ := NativeXor.affine k ι
  refine ⟨NativeXor.Label ι,I,inferInstance,inferInstance,inferInstance,inferInstance,
    X,(fun l ↦ (- A l,t l)),hp,?_⟩
  intro l a
  rw [NativeXor.restrict_signal k ι f hf,h,he,translate_body]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLift

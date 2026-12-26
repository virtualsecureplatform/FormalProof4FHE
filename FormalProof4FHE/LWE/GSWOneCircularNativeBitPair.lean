import FormalProof4FHE.LWE.GSWOneCircularNativeUnitStored

/-! # A low parity and conversion at a fixed matrix -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBit
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)
open Extrapolate (score)

open NativePad (length base hint test rate)
open NativeUnit (unitAt displacement)
open NativeBias (uniform_average)
open Mini.Remix (atRoot smaller)

/-! ## One omitted bit in a noiseless linear hint -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)

open NativeDouble (odd_add even_pair)

def even (i : Fin N) (h : V) := (h i).val % 2 = 0

instance (i : Fin N) (h : V) : Decidable (even k i h) := by
  unfold even
  infer_instance

/-- Set the low bit in position i to one. -/
def fill (i : Fin N) (h : V) : V := if even k i h then h + unitAt i else h

def sign (i : Fin N) (h : V) : ℝ := if even k i h then 1 else -1

theorem odd_step (i : Fin N) (h : V) : even k i (h+unitAt i) ↔ ¬even k i h := by
  simp only [even,Pi.add_apply,unitAt,Pi.single_eq_same,odd_add]
  omega

theorem full (i : Fin N) (h : V) : ¬ even k i (fill k i h) := by
  unfold fill
  split
  next he => exact (odd_step k i h).not.mpr (not_not.mpr he)
  assumption

theorem keeps (i : Fin N) (h : V) : NativeDouble.same k {i} (fill k i h) h := by
  intro j
  simp only [Finset.mem_singleton]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl]
    unfold fill
    split
    next he => simpa only [Pi.add_apply,unitAt,Pi.single_eq_same] using even_pair k (h i) he
    rfl
  rw [ite_eq_right hj]
  unfold fill
  split <;> simp [unitAt,hj]

theorem constant_on_pairs (i : Fin N) {h h' : V} (he : NativeDouble.same k {i} h h') :
    fill k i h = fill k i h' := by
  funext j
  have h1 := keeps k i h j
  have h2 := keeps k i h' j
  specialize he j
  by_cases hj : j = i
  · subst j
    simp only [Finset.mem_singleton,ite_true] at h1 h2 he
    have ha := full k i h
    have hb := full k i h'
    unfold even at ha hb
    apply ZMod.val_injective
    omega
  simp only [Finset.mem_singleton,ite_eq_right hj] at h1 h2 he
  exact h1.trans (he.trans h2.symm)

theorem parity_bit (i : Fin N) (C : Cmat) (s : Ks) (t : Kp) :
    even k i (hint k C t s) ↔
      (LeftoverHash.binarySubsetSum C t i).val % 2 = (if s i then 1 else 0) := by
  by_cases hs : s i = true
  · simp only [even,NativePad.hint,Pi.add_apply,binaryEmbed,hs,ite_true,odd_add]
    omega
  simp [even,NativePad.hint,binaryEmbed,hs]

theorem odd_mean (i : Fin N) (G : (V) → ℝ) :
    (𝔼 h : V, if even k i h then 0 else G h) =
      𝔼 h : V, if even k i h then G (h + unitAt i) else 0 := by
  symm
  refine Fintype.expect_equiv (Equiv.addRight (unitAt i : V)) _ _ fun h ↦ ?_
  simp only [Equiv.coe_addRight]
  by_cases he : even k i h <;> simp [he,odd_step]

theorem balanced (i : Fin N) :
    (𝔼 h : V, if even k i h then (1:ℝ) else 0) = 1/2 := by
  have ha := odd_mean k i (fun _ ↦ 1)
  have he (h : V) : (if even k i h then (0:ℝ) else 1) +
      (if even k i h then 1 else 0) = 1 := by split <;> norm_num
  have hu := Finset.expect_congr (s := Finset.univ) rfl (fun h _ ↦ he h)
  rw [Finset.expect_add_distrib,ha,Finset.expect_const Finset.univ_nonempty] at hu
  linarith

theorem pair_mean (i : Fin N) (F G : (V) → ℝ) :
    (𝔼 h : V, sign k i h * (if even k i h then F (fill k i h) else G (fill k i h))) =
      𝔼 h : V, if even k i h then F (h+unitAt i) - G (h+unitAt i) else 0 := by
  have he (h : V) : sign k i h * (if even k i h then F (fill k i h) else G (fill k i h)) =
      (if even k i h then F (h+unitAt i) else 0) - (if even k i h then 0 else G h) := by
    unfold sign fill
    split <;> simp
  simp_rw [he]
  rw [Finset.expect_sub_distrib,odd_mean,← Finset.expect_sub_distrib]
  exact Finset.expect_congr rfl fun h _ ↦ by split <;> simp

end

/-! ## The public conversion at a fixed matrix and fixed hidden strings -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "scaleOK" => (atRoot k ≤ k)

open NativePad (input fresh_eq freshAt outputMask output_uniform trial_bound_of_small
  small_of_radius trial)
open NativeDouble (noise supported enough)
open NativeBias (iid_average)
local notation "Mask" => PlantedMasks.Mask k
local notation "tape" => ProbComp.sampleIID (count k) (noise k)

/-- Freeze both hidden strings and the public matrix before evaluating
any test. The conversion is given h and the marked batch only. -/
noncomputable def given (d : offer) (s : Ks) (t : Kp) (C : Cmat) (h : V) :=
  𝔼 A : Mask, expectation tape fun e ↦
    Pr[= true | test k d (input k s t A e,C,h)].toReal

theorem given_bound (hk : scaleOK) (hk' : 4 ≤ k) (d : offer) (s : Ks) (t : Kp) (C : Cmat) :
    |given k d s t C (hint k C t s) - observe k d s s| ≤ rate k := by
  rw [fresh_eq,← output_uniform k (by omega) C s]
  refine uniform_average _ _ fun A ↦ ?_
  rw [← expectation_const tape (𝔼 L, freshAt k d s s (outputMask k C s A L))]
  refine iid_average _ _ _ fun e he ↦ ?_
  simp only [test,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine uniform_average _ _ fun L ↦ trial_bound_of_small k hk' d s s t C A e L ?_
  have hn : 0 < narrowPrecision k := by unfold narrowPrecision scale; positivity
  exact small_of_radius k ((enough k hk).trans (Nat.le_mul_of_pos_right _ hn))
    hk' C s s e (supported k e he) L

def translated (d : offer) (z : V) := NativeShift.shifted k d (displacement k z)

theorem given_add (hk : 1 ≤ k) (d : offer) (s : Ks) (t : Kp) (C : Cmat) (h z : V) :
    given k d s t C (h+z) = given k (translated k d z) s t C h := by
  unfold given translated
  rw [← NativeUnit.public_test k hk d z]
  rfl

abbrev Observer := (V) → ViewObserver k

def act (i : Fin N) (D : Observer k) (h : V) :=
  if even k i h then translated k (D (fill k i h)) (unitAt i) else D (fill k i h)

noncomputable def response (i : Fin N) (D : Observer k) (s : Ks) (t : Kp) (C : Cmat) :=
  let h := hint k C t s
  sign k i h * given k (D (fill k i h)) s t C (fill k i h)

noncomputable def target (i : Fin N) (D : Observer k) (s : Ks) (h : V) :=
  sign k i h * observe k (act k i D h) s s

theorem target_bound (i : Fin N) (D : Observer k) (s : Ks) (h : V) :
    |target k i D s h| ≤ 1 := by
  have hs : |sign k i h| = 1 := by unfold sign; split <;> norm_num
  rw [target,abs_mul,hs,one_mul,NativeHints.as_message,score,abs_of_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
  rw [ENNReal.ofReal_one]
  exact probOutput_le_one

theorem response_bound (hk : scaleOK) (hk' : 4 ≤ k) (i : Fin N) (D : Observer k)
    (s : Ks) (t : Kp) (C : Cmat) :
    |response k i D s t C - target k i D s (hint k C t s)| ≤ rate k := by
  simp only [response,target,← mul_sub,abs_mul]
  have hs : |sign k i (hint k C t s)| = 1 := by unfold sign; split <;> norm_num
  rw [hs,one_mul]
  unfold act fill
  split
  · rw [given_add k (by omega)]
    exact given_bound k hk hk' _ _ _ _
  exact given_bound k hk hk' _ _ _ _

theorem target_mean (i : Fin N) (D : Observer k) (h : V) :
    (𝔼 s, target k i D s h) = sign k i h * score realView (act k i D h) := by
  rw [NativeUnit.real_score,Finset.mul_expect]
  rfl

noncomputable def pairGap (i : Fin N) (D : Observer k) (z : V) :=
  score realView (translated k (D z) (unitAt i)) - score realView (D z)

theorem target_pairs (i : Fin N) (D : Observer k) :
    (𝔼 h, 𝔼 s, target k i D s h) =
      𝔼 h : V, if even k i h then pairGap k i D (h + unitAt i) else 0 := by
  simp_rw [target_mean]
  refine Eq.trans ?_ (pair_mean k i
    (fun z ↦ score realView (translated k (D z) (unitAt i))) (fun z ↦ score realView (D z)))
  refine Finset.expect_congr rfl fun h _ ↦ ?_
  unfold act
  split <;> rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBit

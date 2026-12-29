import FormalProof4FHE.LWE.GSWOneCircularActiveProductsSecurity

/-! # Selecting secret coordinates by ordinary public translations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SecretFilter
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open NativeParity (offset)
open ActiveSet (Full)
open IntervalDepth (observe)
open OuterLWE (value)
open IntervalCover (noise)
open FreeSet (aux)
open IntervalBits (loss)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativeShift (shifted shifted_gates shift_ideal)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open IntervalDepth (real_law real_signal)

section

variable (k : ℕ)
local notation "I" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "Rows" => Finset (Fin (dimension k))
local notation "mark" => stamp (native k) (publicSamples k)
local notation "signal" => StoredParity.signal (native k) (publicSamples k)
local notation "µ" => noise k
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)

theorem offset_add (s : Ks) (z v : Obs) :
    offset s (z + v) = offset s z + offset s v := by
  simp only [offset,Prod.fst_add,Prod.snd_add,vecMul_add]
  abel

def choose (i : I) (b : Bool) (v : Y) : Obs :=
  if b then (NativeFixedBody.patch k i v,v) else (-NativeFixedBody.patch k i v,0)

theorem offset_choose (s : Ks) (i : I) (b : Bool) (v : Y) :
    offset s (choose k i b v) = if s i = b then 0 else v := by
  have he : binaryEmbed s ᵥ* NativeFixedBody.patch k i v = if s i then v else 0 := by
    funext j
    change binaryEmbed s ⬝ᵥ Pi.single i (v j) = _
    rw [dotProduct_single]
    cases hi : s i <;> simp [binaryEmbed,hi]
  cases b <;> cases hi : s i <;> simp [offset,choose,vecMul_neg,he,hi]

noncomputable def bias (f : offer) (x : Ks → Y) (s : Ks) (z : Obs) :=
  observe k µ f s (signal s + offset s z) - observe k µ f s (signal s + offset s z + x s)

theorem average (f : offer) (s : Ks) (u v : Y) :
    (𝔼 y : Y, observe k µ f s (u + y)) =
      𝔼 y : Y, observe k µ f s (u + y + v) := by
  symm
  exact Fintype.expect_equiv (Equiv.addRight v) _ _ fun y ↦ by
    simp only [Equiv.coe_addRight,add_assoc]

theorem select (f : offer) (x : Ks → Y) (s : Ks) (z : Obs) (i : I) (b : Bool) :
    (𝔼 v, bias k f x s (z + choose k i b v)) =
      if s i = b then bias k f x s z else 0 := by
  by_cases hb : s i = b
  · simp [bias,offset_add,offset_choose,hb]
  simp only [bias,offset_add,offset_choose,hb,ite_false,← add_assoc,Finset.expect_sub_distrib]
  exact sub_eq_zero.mpr (average k f s _ _)

def Uniform (f : offer) (x : Ks → Y) (δ : ℝ) :=
  ∀ z : Obs, |𝔼 s, bias k f x s z| ≤ δ

theorem branch (f : offer) (x : Ks → Y) {δ : ℝ} (h : Uniform k f x δ)
    (z : Obs) (i : I) (b : Bool) :
    |𝔼 s, if s i = b then bias k f x s z else 0| ≤ δ := by
  simp_rw [← select k f x _ z i b]
  rw [Finset.expect_comm]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun v _ ↦ h _)

theorem combine (f : offer) (x : Ks → Y) {δ : ℝ} (i : I)
    (h : ∀ b, Uniform k f (fun s ↦ x (Function.update s i b)) δ) :
    Uniform k f x (2 * δ) := by
  intro z
  have hb (b : Bool) : |𝔼 s, if s i = b then bias k f x s z else 0| ≤ δ := by
    refine le_trans (le_of_eq ?_) (branch k f _ (h b) z i b)
    refine congrArg abs (Finset.expect_congr rfl ?_)
    intro s _
    by_cases he : s i = b
    · simp [bias,← he]
    simp [he]
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hb false) (hb true))
  refine (le_of_eq ?_).trans (abs_add_le _ _)
  rw [← Finset.expect_add_distrib]
  refine congrArg abs (Finset.expect_congr rfl ?_)
  intro s _
  cases s i <;> simp

theorem localize (f : offer) (A : Rows) (x : Ks → Y) {δ : ℝ}
    (hx : ∀ s t : Ks, (∀ i ∈ A, s i = t i) → x s = x t)
    (h : ∀ s, Uniform k f (fun _ ↦ x s) δ) :
    Uniform k f x (2^A.card * δ) := by
  induction A using Finset.induction_on generalizing x with
  | empty =>
    let t : Ks := fun _ ↦ false
    have hh : x = fun _ ↦ x t := funext fun _ ↦ hx _ _ (by simp)
    rw [hh]
    simpa using h t
  | @insert i A hi ih =>
    rw [Finset.card_insert_of_notMem hi,pow_succ',mul_assoc]
    refine combine k f x i fun b ↦ ih _ ?_ (fun s ↦ h _)
    intro s t he
    apply hx
    intro j hj
    by_cases hj' : j = i
    · simp [hj']
    simpa [hj'] using he j ((Finset.mem_insert.mp hj).resolve_left hj')

noncomputable def translated (f : offer) (z : Obs) := score realView (shifted k f z)

theorem conditional (f : offer) (z : Obs) (s : Ks) :
    IntervalDepth.law k µ mark s (shifted k f z) =
      observe k µ f s (signal s + offset s z) := by
  have h : IntervalDepth.law k µ mark s (shifted k f z) =
      value k µ f s (mark s + z) := by
    simp only [IntervalDepth.law,value,NativePublic.run,liftObserver,
      NativeShift.shifted,unpack,readView_storeTranscript,add_assoc]
  rw [h,value,NativeParity.offset_run,offset_add,NativePatch.stamp_offset]
  rfl

theorem translated_eq (f : offer) (z : Obs) :
    translated k f z = 𝔼 s, observe k µ f s (signal s + offset s z) := by
  rw [translated,real_law]
  exact Finset.expect_congr rfl fun s _ ↦ conditional k f z s

theorem diff (f : offer) (z : Obs) (x : Y) :
    (𝔼 s, bias k f (fun _ ↦ x) s z) =
      translated k f z - translated k f (z + (0,x)) := by
  simp only [bias,translated_eq,offset_add,Finset.expect_sub_distrib]
  simp [offset,add_assoc]

theorem plain (f : offer) : translated k f 0 = score realView f := by
  rw [translated_eq,real_law]
  simp [offset,real_signal]

end

end FormalProof4FHE.LWE.GSWOneCircular.SecretFilter

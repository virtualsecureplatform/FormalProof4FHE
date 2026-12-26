import FormalProof4FHE.LWE.GSWOneCircularNativeUnitHidden
import FormalProof4FHE.LWE.GSWOneCircularNativeShiftTranslation

/-! # The full gadget added to one hidden control of the original stored key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeUnit
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)
open Extrapolate (score)

open NativePad (Test test)
open NativeDouble (sample)
open Mini.Remix (atRoot smaller)

/-! ## One hidden hint increment for the original stored game -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

open NativePad (mark markBatch field disclosed convert trial)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

def displacement (z : Shift k) : Obs := markBatch k (disclosed k z)

theorem mark_add (hk : 1 ≤ k) (x z : Shift k) (u : Option (Fin N)) (c : Fin M) :
    mark k (disclosed k (x + z)) u c =
      mark k (disclosed k x) u c + mark k (disclosed k z) u c := by
  unfold mark
  cases field k c with
  | none => simp
  | some p =>
    obtain ⟨i,j,l⟩ := p
    by_cases hu : Fin.cases none some j = u
    · simp only [ite_eq_left hu,disclosed]
      split
      · simp
      simp only [Pi.add_apply,mul_add,NativePad.lift_eq k hk,map_add]
    simp only [ite_eq_right hu,add_zero]

theorem displacement_add (hk : 1 ≤ k) (x z : Shift k) :
    displacement k (x+z) = displacement k x + displacement k z := by
  apply Prod.ext
  · exact funext fun i ↦ funext fun c ↦ mark_add k hk x z (some i) c
  exact funext fun c ↦ mark_add k hk x z none c

theorem public_test (hk : 1 ≤ k) (d : offer) (z : Shift k) :
    add k (test k d) z = test k (NativeShift.shifted k d (displacement k z)) := by
  have he (x : Shift k) :
      markBatch k (disclosed k (x+z)) = markBatch k (disclosed k x) + displacement k z :=
    displacement_add k hk x z
  funext p
  simp only [add,move,test,trial,NativeShift.shifted,unpack,readView_storeTranscript,convert,he]
  simp only [← add_assoc,add_right_comm _ (displacement k z)]

def tests (d : ∀ i, ViewObserver i) := fun i ↦ test i (d i)

def translated (d : ∀ i, ViewObserver i) (z : ∀ i, Shift i) :=
  fun i ↦ NativeShift.shifted i (d i) (displacement i (z i))

theorem translated_small (P : Polynomial ℕ) (d : ∀ i, ViewObserver i) (hd : Small d P)
    (z : ∀ i, Shift i) : Small (translated d z) (queryPoly P) :=
  fun i ↦ NativeShift.shifted_gates i P _ (hd i) _

theorem translated_eq (d : ∀ i, ViewObserver i) (z : ∀ i, Shift i) :
    ∀ᶠ i in atTop, shifted (tests d) z i = tests (translated d z) i := by
  filter_upwards [eventually_ge_atTop 1] with i hi
  exact public_test i hi _ _

theorem test_uniform_iff (hl : Hard dimension) : Circular ↔
    ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P → Uniform (tests d) := by
  rw [NativeDouble.circular_iff hl]
  constructor
  · intro h P d hd
    exact (NativeDouble.raw_iff hl _ _ (NativePad.test_efficient P d hd)).mpr (h P d hd)
  intro h P d hd
  exact (NativeDouble.raw_iff hl _ _ (NativePad.test_efficient P d hd)).mp (h P d hd)

/-- The sole change between these two hint experiments is the addition
of one in one hidden word. The test includes conversion to all stored
rows for the original polynomial-size observer. -/
theorem circular_iff (hl : Hard dimension) : Circular ↔
    ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P → Hidden (tests d) := by
  rw [test_uniform_iff hl]
  constructor
  · intro h P d hd
    refine hidden_of_uniform (tests d) (h P d hd) fun z ↦ ?_
    refine negligible_of_eventuallyLE ?_ (h _ _ (translated_small P d hd z))
    filter_upwards [translated_eq d z] with i hi
    rw [hi]
  intro h P d hd
  refine uniform_of_hidden hl _ _ (NativePad.test_efficient P d hd) fun z ↦ ?_
  refine negligible_of_eventuallyLE ?_ (h _ _ (translated_small P d hd z))
  filter_upwards [translated_eq d z] with i hi
  rw [hi]

end

/-! ## Restoring the low gadget levels in the stored comparison -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "b" => GSWOneCircular.weight k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "scaleOK" => (atRoot k ≤ k)

open NativePad (missing encode fresh_eq freshAt rate)
open NativeBias (uniform_average)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open IntervalCover.Circuit.Gates.Decode (unpack)
open TFHE.NoiseBounds

def residual (s w : Ks) : Body := binaryEmbed s ᵥ* (missing k w).1 - (missing k w).2

theorem residual_bound (hk : 4 ≤ k) (s w : Ks) (j : Fin M) :
    (mag (residual k s w j)).natAbs ≤ NativePad.overhead k := by
  rw [residual,Pi.sub_apply]
  refine (centeredRepr_sub_natAbs_le _ _).trans ((Nat.add_le_add
    (HelperEntropy.inner_bound s _ b (NativePad.error_mask k hk w) j)
    (NativePad.error_body k hk w j)).trans ?_)
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem restore_gadget (s w : Ks) (A : Mask) (f : Body) :
    encode k s A f + mark s + displacement k (binaryEmbed w) =
      ((A-(missing k w).1,binaryEmbed s ᵥ* (A-(missing k w).1) + residual k s w + f)
        + mark s) + mark w := by
  have he : mark w = displacement k (binaryEmbed w) + missing k w := by
    rw [missing,displacement,add_sub_cancel]
  rw [he]
  apply Prod.ext <;>
    simp only [encode,residual,Prod.fst_add,Prod.snd_add,vecMul_sub] <;> abel

theorem restore_at (hk : 4 ≤ k) (d : offer) (s w : Ks) (A : Mask) :
    |freshAt k (NativeShift.shifted k d (displacement k (binaryEmbed w))) s s A -
      freshAt k (NativeShift.shifted k d (mark w)) s s (A-(missing k w).1)| ≤ rate k := by
  let B := A - (missing k w).1
  have h := Affine.Lossy.flood (wideRadius k) (retries k) (NativePad.overhead k)
    (binaryEmbed s ᵥ* B) (residual k s w) (residual_bound k hk s w)
    (fun y ↦ d (save ((B,y) + mark s + mark w)))
  simp only [freshAt,NativeShift.shifted,unpack,readView_storeTranscript,restore_gadget]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans h

theorem restore_score (hk : 4 ≤ k) (d : offer) (s w : Ks) :
    |observe k (NativeShift.shifted k d (displacement k (binaryEmbed w))) s s -
      observe k (NativeShift.shifted k d (mark w)) s s| ≤ rate k := by
  rw [fresh_eq,fresh_eq]
  have he : (𝔼 A, freshAt k (NativeShift.shifted k d (mark w)) s s A) =
      𝔼 A : Mask, freshAt k (NativeShift.shifted k d (mark w)) s s (A-(missing k w).1) := by
    symm
    exact Fintype.expect_equiv (Equiv.subRight (missing k w).1) _ _ fun _ ↦ rfl
  rw [he]
  exact uniform_average _ _ (restore_at k hk d s w)

theorem real_score (d : offer) :
    score realView d = 𝔼 s, observe k d s s := by
  rw [Tangent.Clique.Direct.Complement.real_score]
  simp only [observe_mark]

theorem comparison (hk : scaleOK) (hk' : 4 ≤ k) (d : offer) :
    |score (sample k id) (test k d) - score realView d| ≤ rate k := by
  rw [real_score]
  exact NativeDouble.comparison k hk hk' d id

/-- A binary translation of the hint corresponds, up to negligible
error, to adding the full gadget at the selected controls. -/
theorem add_score (hk : scaleOK) (hk' : 4 ≤ k) (d : offer) (w : Ks) :
    |value k (test k d) (binaryEmbed w) -
      score realView (NativeShift.shifted k d (mark w))| ≤ rate k + rate k := by
  rw [value,public_test k (by omega)]
  refine (abs_sub_le _ _ _).trans (add_le_add (comparison k hk hk' _) ?_)
  rw [real_score,real_score]
  exact uniform_average _ _ fun s ↦ restore_score k hk' d s w

attribute [local instance] NativeFlip.dim_ne

def one (i : Fin N) : Ks := fun j ↦ decide (j = i)

theorem unit_eq (i : Fin N) : unitAt i = (binaryEmbed (one k i) : Shift k) := by
  funext j
  by_cases hj : j = i <;> simp [unitAt,one,binaryEmbed,hj]

/-- Starting with the actual fresh self-key, add the entire gadget
matrix at one hidden control. The public rows are carried through. -/
def incremented : ProbComp (StoredParity.Circuit.View k) := do
  let i ← $ᵗ Fin N
  let X ← realView
  return save (unpack (native k) pub X + mark (one k i))

theorem incremented_score (d : offer) :
    score (incremented k) d = 𝔼 i, score realView (NativeShift.shifted k d (mark (one k i))) := by
  unfold score incremented
  simp only [bind_assoc,LawfulMonad.pure_bind,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,← Fintype.expect_eq_sum_div_card]
  rfl

theorem incremented_bound (hk : scaleOK) (hk' : 4 ≤ k) (d : offer) :
    |score (once k) (test k d) - score (incremented k) d| ≤ rate k + rate k := by
  rw [once_zero,incremented_score]
  refine uniform_average _ _ fun i ↦ ?_
  rw [unit_eq]
  exact add_score k hk hk' d _

theorem stored_iff (d : ∀ i, ViewObserver i) :
    Hidden (tests d) ↔
    negligible (fun i ↦ ENNReal.ofReal |score (incremented i) (d i) -
      score (GSWOneCircular.real (native i) (dimension i) (publicSamples i) (fresh i)) (d i)|) := by
  unfold Hidden tests gap
  apply NativeDouble.change_score
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add NativePad.rate_small NativePad.rate_small) NativePad.rate_small)
  filter_upwards [smaller,eventually_ge_atTop 4] with i hi hk
  apply ENNReal.ofReal_le_ofReal
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (incremented_bound i hi hk _) (comparison i hi hk _))

theorem circular_iff_incremented (hl : Hard dimension) : Circular ↔
    ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
      negligible (fun i ↦ ENNReal.ofReal |score (incremented i) (d i) -
        score (GSWOneCircular.real (native i) (dimension i) (publicSamples i) (fresh i)) (d i)|) := by
  rw [circular_iff hl]
  constructor
  · exact fun h P d hd ↦ (stored_iff d).mp (h P d hd)
  exact fun h P d hd ↦ (stored_iff d).mpr (h P d hd)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeUnit

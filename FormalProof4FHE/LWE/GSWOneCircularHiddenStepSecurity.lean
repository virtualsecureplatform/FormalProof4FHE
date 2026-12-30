import FormalProof4FHE.LWE.GSWOneCircularHiddenStepBound
import FormalProof4FHE.LWE.GSWOneCircularSecretFilterSecurity

/-! # Stored GSW security and one hidden increment of a control response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HiddenStep
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open ActiveSet (Full)
open IntervalCover (noise)
open NativeShift (shifted shifted_gates)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open SecretFilter (translated shift_twice)
open Finset

/-! ## A fresh stored key with one unannounced response increment -/

section

/-- Positions include all gadget levels and diagonal pairs. -/
theorem inhabited (k : ℕ) :
    Nonempty (Fin (dimension k) × Fin (dimension k) × Fin (width k)) := by
  have hd := dimension_ge k
  have hw : 0 < width k := pow_pos (scale_pos k) 2
  exact ⟨⟨0,by omega⟩,⟨0,by omega⟩,⟨0,hw⟩⟩

attribute [local instance] inhabited

variable (k : ℕ)
local notation "N" => dimension k
local notation "q" => modulus k
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Obs" => HelperEntropy.Observation k
local notation "Slot" => Fin (dimension k) × Fin (dimension k) × Fin (width k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "S" => StoredParity.Circuit.wires k

def delta (a : Slot) : Obs :=
  (0,Pi.single (levelRow k (a.1,a.2.1.succ) a.2.2) ((2:ZMod q)^a.2.2.val))

/-- Sample the position independently of the genuine stored key. Return
the complete view, including its public rows, without the position. -/
def changed : ProbComp (view) := do
  let a ← $ᵗ Slot
  let X ← realView
  return storeTranscript g (n := N) (p := pub) (unpack g pub X + delta k a)

noncomputable def gap (F : offer) := |score realView F - score (changed k) F|

theorem average (F : offer) :
    score (changed k) F = 𝔼 a, translated k F (delta k a) := by
  simp only [score,changed,bind_assoc,LawfulMonad.pure_bind,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card,
    translated]
  rfl

theorem pointwise (F : offer) (x : Obs) : translated k F x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  simpa only [ENNReal.toReal_one,translated,score] using ENNReal.toReal_mono ENNReal.one_ne_top
    (show Pr[= true | realView >>= shifted k F x] ≤ 1 from probOutput_le_one)

theorem stable (F : offer) {ε : ℝ} (h : ∀ x : Obs, gap k (shifted k F x) ≤ ε) :
    Stable (translated k F) (delta k) ε := by
  intro x
  have hx := h x
  rw [gap,average] at hx
  simp only [shift_twice,show ∀ a, delta k a + x = x + delta k a from
    fun _ ↦ add_comm _ _] at hx
  exact hx

theorem fixed (P : Polynomial ℕ) {ε : ℝ}
    (h : ∀ F : offer, Mixture S F ((queryPoly P).eval k) → gap k F ≤ ε)
    (F : offer) (hf : Mixture S F (P.eval k)) (a : Slot) :
    |score realView F - translated k F (delta k a)| ≤ Real.sqrt (4 * Fintype.card (Slot) * ε) := by
  have hs := stable k F (fun x ↦ h _ (shifted_gates k P F hf x))
  have hb := increment _ _ a hs (pointwise k F) 0
  rwa [zero_add,SecretFilter.plain] at hb

theorem single (P : Polynomial ℕ) {ε : ℝ}
    (h : ∀ F : offer, Mixture S F ((queryPoly P).eval k) → gap k F ≤ ε)
    (F : offer) (hf : Mixture S F (P.eval k)) :
    SecretFilter.Single k F (Real.sqrt (4 * Fintype.card (Slot) * ε)) :=
  fun i j l _ _ ↦ fixed k P h F hf (i,j,l)

theorem upper (F : offer) {ε : ℝ}
    (h : ∀ a, |score realView F - translated k F (delta k a)| ≤ ε) :
    gap k F ≤ ε := by
  rw [gap,average,← expect_const (ι := Slot) univ_nonempty (score realView F),
    ← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty (fun a _ ↦ h a))

end

/-! ## A common bound from deterministic tests of the hidden position -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Slot" => Fin (dimension k) × Fin (dimension k) × Fin (width k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)

theorem maximum (b : ℕ) :
    ∃ f : view → Bool, Builds S {f} b ∧
      ∀ F : offer, Mixture S F b → gap k F ≤ gap k (pureD f) := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  let A := univ.filter (fun f : view → Bool ↦ Builds S {f} b)
  have hn : A.Nonempty := ⟨fun _ ↦ false, mem_filter.mpr
    ⟨mem_univ _,.budget (.constant _ _) (Nat.zero_le _)⟩⟩
  obtain ⟨f,hf,hm⟩ := exists_max_image A (fun f ↦ gap k (pureD f)) hn
  refine ⟨f,(mem_filter.mp hf).2,?_⟩
  intro F hF
  obtain ⟨u,hu,hg⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _
    hF realView (changed k)
  exact hg.trans (hm u (mem_filter.mpr ⟨mem_univ _,hu⟩))

theorem factor :
    4 * (Fintype.card (Slot):ℝ) =
      (((16 * (Polynomial.X+1)^12 : Polynomial ℕ).eval k:ℕ):ℝ) := by
  have hd : dimension k = 2 * (k+1)^5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]
  simp only [Fintype.card_prod,Fintype.card_fin,hd,width,scale,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_ofNat]
  push_cast
  ring

end

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-- Compare the real stored key to the key with one hidden change.
No random position or auxiliary challenge is passed to the circuit. -/
def Tests := ∀ (P : Polynomial ℕ) (f : ∀ k, StoredParity.Circuit.View k → Bool),
  (∀ k, Builds (wires k) {f k} (P.eval k)) →
    negligible (fun k ↦ ENNReal.ofReal (gap k (fun X ↦ pure (f k X))))

theorem one (h : Tests) : SecretFilter.One := by
  intro P
  choose f hf hu using fun k ↦ maximum k ((queryPoly P).eval k)
  let ε (k : ℕ) := gap k (fun X ↦ pure (f k X))
  let Q : Polynomial ℕ := 16 * (Polynomial.X+1)^12
  have hs : negligible (fun k ↦ ENNReal.ofReal (((Q.eval k:ℕ):ℝ) * ε k)) :=
    scaled Q (h _ f hf)
  refine ⟨fun k ↦ Real.sqrt (((Q.eval k:ℕ):ℝ) * ε k),?_,Eventually.of_forall fun k ↦
    ⟨Real.sqrt_nonneg _,?_⟩⟩
  · refine SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _) ?_
    have he (k : ℕ) : 0 ≤ ((Q.eval k:ℕ):ℝ) * ε k :=
      mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    refine negligible_of_eventuallyLE (Eventually.of_forall fun k ↦ ?_) hs
    exact ENNReal.ofReal_le_ofReal (Real.sq_sqrt (he k)).le
  · intro F hF
    have ht := single k P (ε := ε k) (hu k) F hF
    rwa [factor k] at ht

def Private := ∀ (P : Polynomial ℕ) (F : DigitSlice.Observers), Small F P →
  negligible (fun k ↦ ENNReal.ofReal (gap k (F k)))

theorem tests (h : Private) : Tests := by
  intro P f hf
  exact h P (fun i X ↦ pure (f i X)) (fun i ↦ SecretFilter.deterministic i _ (hf i))

theorem of_uniform (h : SecretFilter.UniformReal) : Private := by
  intro P F hF
  obtain ⟨ε,he,hu⟩ := h P
  obtain ⟨γ,hg,hv⟩ := h (queryPoly P)
  refine negligible_of_eventuallyLE (Eventually.of_forall fun i ↦ ?_)
    (negligible_ofReal_add he hg)
  apply ENNReal.ofReal_le_ofReal
  refine upper i (F i) fun a ↦ ?_
  exact (SecretFilter.triangle i (F i) _).trans (add_le_add ((hu i).2 _ (hF i))
    ((hv i).2 _ (shifted_gates i P _ (hF i) _)))

/-- One pair of distributions, with no disclosed index, suffices even
when only deterministic tests of that pair are assumed secure. -/
theorem tests_iff (hl : OuterLWE.Secure FreeSet.index FreeSet.aux) : Full ↔ Tests :=
  ⟨fun h ↦ tests (of_uniform (SecretFilter.uniform_real hl h)),
    fun h ↦ (SecretFilter.one_iff hl).mpr (one h)⟩

theorem full_iff (hl : OuterLWE.Secure FreeSet.index FreeSet.aux) : Full ↔ Private :=
  ⟨fun h ↦ of_uniform (SecretFilter.uniform_real hl h),
    fun h ↦ (tests_iff hl).mpr (tests h)⟩

theorem family (hl : OuterLWE.Secure FreeSet.index FreeSet.aux) (h : Tests) :
    Operational.Reusable noise ∧ Full :=
  ⟨Operational.interval_correct,(tests_iff hl).mpr h⟩

end FormalProof4FHE.LWE.GSWOneCircular.HiddenStep

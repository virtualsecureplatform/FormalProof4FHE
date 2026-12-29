import FormalProof4FHE.LWE.GSWOneCircularSecretFilterAverage

/-! # Comparing one response under the genuine key law -/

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

/-! ## Full security and a common uniform bound -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Obs" => HelperEntropy.Observation k
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)

local notation "S" => StoredParity.Circuit.wires k
open IntervalFifteen (price center)
open OuterLWE (Close)

theorem deterministic (f : view → Bool) {b : ℕ} (hf : Builds S {f} b) : Mixture S (pureD f) b := by
  refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f,fun _ ↦ zero_le_one,
    by simp,fun _ ↦ hf,fun _ ↦ ?_⟩
  simp

noncomputable def distance (f : offer) := |score realView f - score idealView f|

theorem maximum (b : ℕ) :
    ∃ f : offer, Mixture S f b ∧ ∀ F : offer, Mixture S F b → distance k F ≤ distance k f := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  let A := Finset.univ.filter (fun f : view → Bool ↦ Builds S {f} b)
  have hn : A.Nonempty := ⟨fun _ ↦ false, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,.budget (.constant _ _) (Nat.zero_le _)⟩⟩
  obtain ⟨f,hf,hh⟩ := Finset.exists_max_image A (fun t ↦ distance k (pureD t)) hn
  refine ⟨pureD f,deterministic k f (Finset.mem_filter.mp hf).2,?_⟩
  intro F hF
  obtain ⟨u,hu,hg⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _ hF realView idealView
  exact hg.trans (hh u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩))

theorem shift_twice (f : offer) (z y : Obs) :
    translated k (shifted k f z) y = translated k f (y+z) := by
  unfold translated
  refine congrArg (score realView) ?_
  funext X
  simp only [NativeShift.shifted,unpack,readView_storeTranscript,add_assoc]

end


def UniformReal := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧ ∀ i, 0 ≤ δ i ∧
    ∀ F : ViewObserver i, Mixture (StoredParity.Circuit.wires i) F (P.eval i) → distance i F ≤ δ i

theorem uniform_real (hl : OuterLWE.Secure FreeSet.index aux) (h : Full) : UniformReal := by
  intro P
  choose F hf hu using fun i ↦ maximum i (P.eval i)
  refine ⟨fun i ↦ distance i (F i),?_,fun i ↦ ⟨abs_nonneg _,hu i⟩⟩
  obtain ⟨ε,he,hc⟩ := OuterLWE.family hl P
  have hd := h P F hf
  unfold DigitSlice.Secure at hd
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hd (IntervalFifteen.price_small he))
  filter_upwards [FreeSet.ready] with i hi
  exact ENNReal.ofReal_le_ofReal ((abs_sub_le _ _ _).trans
    (add_le_add le_rfl (ActiveSet.zero_score i hi _ P (hf i) (hc i))))

/-! ## Equivalence to a public shift of just one high response -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "q" => modulus k
local notation "I" => Fin (dimension k)
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)

local notation "w" => width (FreeSet.index k)

open IntervalFifteen (price center)
open OuterLWE (Close)

def Single (f : offer) (δ : ℝ) :=
  ∀ (i j : I) (l : Fin W), i ≠ j → W-w ≤ l.val →
    |score realView f -
      translated k f (0,Pi.single (levelRow k (i,j.succ) l) ((2:ZMod q)^l.val))| ≤ δ

theorem shifted_single (f : offer) {δ : ℝ} (h : ∀ z : Obs, Single k (shifted k f z) δ) :
    Tests k f Finset.univ δ := by
  intro i j l _ _ hne hl z
  have ht := h z i j l hne hl
  rw [shift_twice,add_comm] at ht
  exact ht

theorem triangle (f : offer) (z : Obs) :
    |score realView f - translated k f z| ≤ distance k f + distance k (shifted k f z) := by
  unfold distance translated
  rw [shift_ideal,abs_sub_comm (score realView (shifted k f z))]
  exact abs_sub_le _ _ _

end


def One := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧
      ∀ F : ViewObserver i, Mixture (StoredParity.Circuit.wires i) F (P.eval i) → Single i F (δ i)

theorem one_of_uniform (h : UniformReal) : One := by
  intro P
  obtain ⟨ε,he,hu⟩ := h P
  obtain ⟨γ,hg,hv⟩ := h (queryPoly P)
  refine ⟨_,negligible_ofReal_add he hg,Eventually.of_forall fun i ↦
    ⟨add_nonneg (hu i).1 (hv i).1,?_⟩⟩
  intro F hf a b l _ _
  exact (triangle i F _).trans (add_le_add ((hu i).2 F hf)
    ((hv i).2 _ (shifted_gates i P F hf _)))

theorem local_of_one (h : One) : Local := by
  intro P
  obtain ⟨δ,hd,ht⟩ := h (queryPoly P)
  refine ⟨δ,hd,?_⟩
  filter_upwards [FreeSet.ready,ht] with i hi hu
  refine ⟨hu.1,fun f hf ↦ all i hi _ (shifted_single i _ ?_)⟩
  exact fun z ↦ hu.2 _ (shifted_gates i P _ (deterministic i f hf) z)

theorem local_iff (hl : OuterLWE.Secure FreeSet.index aux) : Full ↔ Local :=
  ⟨fun h ↦ local_of_one (one_of_uniform (uniform_real hl h)),sufficient hl⟩

theorem one_iff (hl : OuterLWE.Secure FreeSet.index aux) : Full ↔ One :=
  ⟨fun h ↦ one_of_uniform (uniform_real hl h),fun h ↦ sufficient hl (local_of_one h)⟩

end FormalProof4FHE.LWE.GSWOneCircular.SecretFilter

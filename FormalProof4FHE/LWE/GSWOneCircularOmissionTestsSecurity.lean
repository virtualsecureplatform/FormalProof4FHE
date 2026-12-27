import FormalProof4FHE.LWE.GSWOneCircularAdaptiveOmissionTransport

/-! # Bounding a data-dependent change by checks on an independent uniform view -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.OmissionTests

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

open SparseClique (few supports center encode identity changeGap shift translate)
open HiddenPositions (Choices Enough risk reachNear reachFar)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (order)

open BlockChoice (countAt cells hint support secret Draw)
open MarkedCells (capacity covers picked hit Pairs)
open SparseFlip (indicator)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow gadgetBlock signal_product)
open SparseClique (slope direction cross)

open PairRecord (active trim)
open NativeMarks (keep)

open NativeRecord (Records effect put)

open Sketch (accept)
open NativeHints (proxy_body erase_lower)

open NativeBlock (Price Apart)
open AdaptiveOmission (Stable flag)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

/-! ## Disclosing any bits outside a reserved subset while checking a failure -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "fix" => observe k
local notation "adj" => observeBody k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "obs" => HelperEntropy.Observation k

local notation "set" => Finset (Fin (dimension k))

def Public (A : set) {J : Type} (f : Ks → J) : Prop :=
  ∀ s t, Apart A s t → f t = f s

theorem outside {A T : set} (ha : A ⊆ T) :
    Public k A (fun s ↦ adjust k T (record k T s)) := by
  intro s t ht
  apply congrArg (adjust k T)
  funext j
  exact ht j.val (fun h ↦ (Finset.mem_compl.mp j.property) (ha h))

variable (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k (fresh k) d ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
include hp hδ

theorem compare {A : set} (ha : d ≤ A.card) (D : Ks → offer) (Z : Ks → obs)
    (hd : ∀ s, Mixture wire (D s) (P.eval k)) (hD : Public k A D) (hZ : Public k A Z) :
    (𝔼 s, |score (translated k s (Z s)) (D s) - score fair (D s)|) ≤ δ := by
  let F (s : Ks) := NativeResize.query k (D s) (Z s)
  have hm (s : Ks) : NativeBlock.Few k F A s 1 := by
    refine ⟨{NativeBlock.row k (F s)},by simp,fun t ht ↦ ?_⟩
    simp only [Finset.mem_singleton,F,hD s t ht,hZ s t ht]
  have hh := NativeBlock.priced k (fresh k) hp hδ F
    (fun s ↦ NativeResize.query_gate k _ P (hd s) _) (fun _ ↦ A) (fun _ _ _ ↦ rfl) hm
  simpa only [NativeBlock.shortfall,ite_eq_right (not_lt.mpr ha),
    Finset.expect_const Finset.univ_nonempty,add_zero,NativeBlock.loss,F,
    NativeResize.query_fresh,NativeResize.query_fair] using hh

theorem baseline {T : set} (ht : d ≤ T.card) {D : offer}
    (hd : Mixture wire D (P.eval k)) :
    (𝔼 s, |adj D s (body k T s) - fix D s (blank k)|) ≤ δ + δ := by
  simp_rw [proxy_body,as_message]
  have hD : Public k T (fun _ ↦ D) := fun _ _ _ ↦ rfl
  have h₁ := compare k P hp hδ ht _ _ (fun _ ↦ hd) hD (outside k (Finset.Subset.refl T))
  have h₂ := compare k P hp hδ ht _ (fun _ ↦ stamp (native k) Pub (blank k))
    (fun _ ↦ hd) hD (fun _ _ _ ↦ rfl)
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦
    (abs_sub_le _ (score fair D) _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

end

/-! ## Testing a family of exceptional events separately -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "wire" => StoredParity.Circuit.wires k
local notation "adj" => observeBody k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "View" => StoredParity.Circuit.View k

local notation "set" => Finset (Fin (dimension k))

local notation "Bad" => Bits (dimension k) → StoredParity.Circuit.View k → Bool
local notation "PriceAt" P:arg d:arg ε:arg =>
  Price k (fresh k) d (Polynomial.eval k (queryPoly P)) 1 ε
local notation "pureTest" g:arg => (fun x ↦ (pure (g x) : ProbComp Bool))

variable {I : Type} [Fintype I]

def eligible (T : set) (d b : ℕ) (F : Bad) :=
  ∃ A ⊆ T, d ≤ A.card ∧ Public k A F ∧ ∀ s, Builds wire {F s} b

noncomputable def chance (F : Bad) :=
  𝔼 s, score fair (pureTest (F s))

theorem bounded {F : Bad} {η : ℝ}
    (h : ∀ x, (𝔼 s, if F s x then (1:ℝ) else 0) ≤ η) : chance k F ≤ η := by
  have he (s : Ks) : score fair (pureTest (F s)) =
      expectation fair (fun x ↦ if F s x then (1:ℝ) else 0) := by
    rw [Extrapolate.score,PartialSearch.event]
    apply congrArg (expectation fair)
    funext x
    cases F s x <;> simp
  unfold chance
  simp_rw [he]
  have hc : expectation fair (fun _ ↦ η) = η := expectation_const _ _
  refine le_trans ?_ hc.le
  unfold expectation
  rw [Finset.expect_sum_comm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

def any (F : I → Bad) (s : Ks) (x : View) := ∃ i, F i s x = true

theorem union (F : I → Bad) (s : Ks) (P : ProbComp View) :
    score P (flag k (any k F s)) ≤ ∑ i, score P (pureTest (F i s)) := by
  simp only [Extrapolate.score,PartialSearch.event,expectation]
  rw [Finset.sum_comm (s := Finset.univ (α := I))]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  by_cases h : any k F s x
  · have hh := h
    obtain ⟨i,hi⟩ := hh
    refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦
      Pr[= true | (pure (F i s x) : ProbComp Bool)].toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i))
    simp [flag,h,hi]
  simp only [flag,decide_eq_false h]
  exact le_trans (by simp : Pr[= true | (pure false : ProbComp Bool)].toReal ≤ 0)
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

theorem price (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : PriceAt P d δ) (hδ : 0 ≤ δ) {T : set} {F : Bad}
    (hf : eligible k T d (P.eval k) F) :
    (𝔼 s, adj (pureTest (F s)) s (body k T s)) ≤ δ + chance k F := by
  obtain ⟨A,ha,hd,he,hg⟩ := hf
  let D (s : Ks) := pureTest (F s)
  have hb (s : Ks) : Mixture wire (D s) (P.eval k) :=
    ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ F s,by simp,by simp,fun _ ↦ hg s,by simp [D]⟩
  have hh : Public k A D := by
    intro s t ht
    simp only [D,he s t ht]
  simp_rw [proxy_body]
  rw [← sub_le_iff_le_add,chance,← Finset.expect_sub_distrib]
  refine le_trans ?_ (compare k P hp hδ hd D _ hb hh (outside k ha))
  exact Finset.expect_le_expect fun _ _ ↦ le_abs_self _

theorem tested (P : Polynomial ℕ) {d : ℕ} {δ η : ℝ}
    (hp : PriceAt P d δ) (hδ : 0 ≤ δ) {T : set} {F : I → Bad}
    (hf : ∀ i, eligible k T d (P.eval k) (F i)) (hη : ∀ i, chance k (F i) ≤ η) :
    (𝔼 s, adj (flag k (any k F s)) s (body k T s)) ≤ (Fintype.card I:ℝ)*(δ + η) := by
  refine le_trans (b := 𝔼 s, ∑ i, adj (pureTest (F i s)) s (body k T s)) ?_ ?_
  · exact Finset.expect_le_expect fun s _ ↦ union k F s _
  rw [Finset.expect_sum_comm,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ ↦ (price k P hp hδ (hf i)).trans (add_le_add le_rfl (hη i))

end

/-! ## An upper bound using failures on a uniform stored input -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Mask" => PlantedMasks.Mask k
local notation "adj" => observeBody k
local notation "View" => StoredParity.Circuit.View k

local notation "set" => Finset (Fin (dimension k))

local notation "Bad" => Bits (dimension k) → StoredParity.Circuit.View k → Bool
local notation "PriceAt" P:arg d:arg ε:arg =>
  Price k (fresh k) d (Polynomial.eval k (queryPoly P)) 1 ε

/-- Each failure may use a different undisclosed subset of T. The correction
is a mathematical choice on the observed input and need not be efficient. -/
def Criterion (D : offer) (d b m₀ : ℕ) (η : ℝ) :=
  ∃ T : set, d ≤ T.card ∧ ∃ (I : Type) (_ : Fintype I) (F : I → Bad)
      (B : Ks → View → Mask),
    Fintype.card I ≤ m₀ ∧
    (∀ i, eligible k T d b (F i)) ∧ (∀ i, chance k (F i) ≤ η) ∧
    ∀ s, Stable k D s (upperPart k T s) (any k F s) (B s)

noncomputable def charge (m₀ : ℕ) (δ η : ℝ) := penalty k + (m₀:ℝ)*(δ+η) + (δ+δ)

theorem finite (P : Polynomial ℕ) {d m₀ : ℕ} {δ η : ℝ}
    (hp : PriceAt P d δ) (hδ : 0 ≤ δ) (hn : 0 ≤ η) {D : offer}
    (hd : Mixture wire D (P.eval k)) (hc : Criterion k D d (P.eval k) m₀ η) :
    ReadFilter.gap k D ≤ charge k m₀ δ η := by
  obtain ⟨T,ht,I,hI,F,B,hi,hf,hη,hs⟩ := hc
  have hx := (tested k P hp hδ hf hη).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr hi) (add_nonneg hδ hn))
  refine le_trans ?_ (add_le_add (add_le_add le_rfl hx) (baseline k P hp hδ ht hd))
  rw [← Finset.expect_const Finset.univ_nonempty (penalty k) (ι := Ks),
    ← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  refine (abs_sub_le _ (adj D s (body k T s)) _).trans (add_le_add ?_ le_rfl)
  exact (abs_sub_le _ (adj D s (body k T s + upperPart k T s)) _).trans
    (add_le_add (erase_lower k D T s) (AdaptiveOmission.transport k (hs s) _))

theorem increase {D : offer} {d b b' m₀ : ℕ} {η : ℝ}
    (hc : Criterion k D d b m₀ η) (hh : b ≤ b') :
    Criterion k D d b' m₀ η := by
  obtain ⟨T,ht,I,hI,F,B,hi,hf,hη,hs⟩ := hc
  refine ⟨T,ht,I,hI,F,B,hi,?_,hη,hs⟩
  intro i
  obtain ⟨A,ha,hu,hp,hb⟩ := hf i
  exact ⟨A,ha,hu,hp,fun s ↦ (hb s).budget hh⟩

end

/-! ## Security from a polynomial family of checks with separately reserved coordinates -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem decay (M : Polynomial ℕ) {δ η : ℕ → ℝ}
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i))) (hη : negligible (fun i ↦ ENNReal.ofReal (η i))) :
    negligible (fun i ↦ ENNReal.ofReal (charge i (M.eval i) (δ i) (η i))) :=
  negligible_ofReal_add (negligible_ofReal_add NativeHints.penalty_small
    (scaled M (negligible_ofReal_add hδ hη))) (negligible_ofReal_add hδ hδ)

theorem uniform (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P B M : Polynomial ℕ) {η : ℕ → ℝ}
    (hn : ∀ᶠ i in atTop, 0 ≤ η i) (hη : negligible (fun i ↦ ENNReal.ofReal (η i))) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D : ViewObserver i, Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        Criterion i D (dims (atRoot i)) (B.eval i) (M.eval i) (η i) → ReadFilter.gap i D ≤ ε i := by
  obtain ⟨δ,hδ,hp⟩ := NativeScale.pricing dims hd hl (queryPoly (P+B)) 1
  refine ⟨_,decay M hδ hη,?_⟩
  filter_upwards [hn,hp] with i hi hp'
  intro D hD hC
  rw [Polynomial.eval_one] at hp'
  refine finite i (P+B) hp'.2 hp'.1 hi (ReadGates.increase i hD ?_) (increase i hC ?_) <;>
    rw [Polynomial.eval_add] <;> omega

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P B M : Polynomial ℕ) {η : ℕ → ℝ}
    (hn : ∀ᶠ i in atTop, 0 ≤ η i) (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, Criterion i (D i) (dims (atRoot i)) (B.eval i) (M.eval i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,he,hε⟩ := uniform dims hd hl P B M hn hη
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hε,hc] with i hi hi'
  exact ENNReal.ofReal_le_ofReal ((ReadFilter.advantage_le i (D i)).trans
    (hi (D i) (hD i) hi'))

end

end FormalProof4FHE.LWE.GSWOneCircular.OmissionTests

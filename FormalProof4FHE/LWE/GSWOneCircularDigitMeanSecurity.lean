import FormalProof4FHE.LWE.GSWOneCircularDigitMeanFactor

/-! # Security allowing errors on uniform public data -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitMean
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block hiding probe
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open IntervalBits (out)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open DigitOwner (table Pay)
open DigitSlice (Secure Observers Noises unit)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Charging public exceptional sets once per digit -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "Level" => Fin Wg
local notation "Fun" => HelperEntropy.Observation k → ℝ

def Near (F : Fun) (i : Pos) (c : Col) (j b : ℕ) (δ : ℝ) :=
  ∃ e : (Body) → (Mask) → ℝ, (𝔼 y, 𝔼 A, e y A) ≤ δ ∧
    ∀ y A, Approx k (table k F i c j A y) b (e y A)

def Except (F : Fun) (i : Pos) (c : Col) (j b : ℕ) (δ : ℝ) :=
  ∃ good : (Body) → (Mask) → Bool,
    (𝔼 y, 𝔼 A, if good y A then (0:ℝ) else 1) ≤ δ ∧
      ∀ y A, good y A → Simple k (table k F i c j A y) b

theorem near_of_except (f : ViewObserver k) (i : Pos) (c : Col) (j b : ℕ) {δ : ℝ}
    (h : Except k (out k f) i c j b δ) : Near k (out k f) i c j b δ := by
  obtain ⟨good,ha,ht⟩ := h
  refine ⟨fun y A ↦ if good y A then 0 else 1,ha,?_⟩
  intro y A
  dsimp only
  split
  · exact approx_exact k _ (ht y A ‹_›)
  exact approx_unit k _ b (fun _ _ ↦ unit k f _)

theorem price (F : Fun) (i : Pos) (c : Col) (j : ℕ) {b : ℕ} (hb : b + 2*k ≤ N)
    {δ : ℝ} (h : Near k F i c j b δ) :
    Price k F i c j ((1/2:ℝ)^k + δ) := by
  obtain ⟨e,ha,ht⟩ := h
  refine ⟨fun y A ↦ (1/2:ℝ)^k + e y A,?_,fun y A t ↦ stable k _ hb (ht y A) t⟩
  simp only [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add le_rfl ha

def Tests (F : Fun) (b : ℕ) (δ : ℝ) :=
  ∀ (i : Pos) (u : Fin (N+1)) (d : Level), ∀ j : ℕ, d.val ≤ j → j < W →
    Near k F i (levelRow k (i,u) d) j b δ

theorem bound (χ : ProbComp R) (f : ViewObserver k) {b : ℕ} (hb : b + 2*k ≤ N)
    {δ : ℝ} (hd : 0 ≤ δ) (h : Tests k (out k f) b δ) :
    advantage g N pub χ f ≤ (count k:ℝ) * (2 * ((W:ℝ)*((1/2:ℝ)^k + δ))) := by
  apply DigitOwner.bound_of_pay k χ f
  intro c
  apply NativePad.columns k
    (P := fun a ↦ Pay k (out k f) a (2 * ((W:ℝ)*((1/2:ℝ)^k + δ)))) _ _ c
  · intro j
    refine ⟨fun _ ↦ 0,?_,?_⟩
    · rw [Fintype.expect_const]
      positivity
    intro s v
    simp [NativePatch.stamp_col,NativePad.mark,NativePad.field_public]
  intro i u d
  refine DigitOwner.cover_of_allow k _ _ i d ?_ (by positivity) (fun s ↦
    DigitOwner.active k s i u d)
  exact fun j hd' hj ↦ allowance k _ i _ j (price k _ i _ j hb (h i u d j hd' hj))

noncomputable def total (δ : ℝ) :=
  (count k:ℝ) * (2 * ((W:ℝ)*((1/2:ℝ)^k + δ)))

theorem small {δ : ℕ → ℝ} (hd : negligible (fun i ↦ ENNReal.ofReal (δ i))) :
    negligible (fun i ↦ ENNReal.ofReal (total i (δ i))) := by
  have h := scaled rowPolynomial (scaled 2 (scaled ((Polynomial.X+1)^2)
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible hd)))
  refine negligible_of_le ?_ h
  intro i
  rw [total,rowPolynomial_eval,Polynomial.eval_ofNat,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Nat.cast_ofNat]
  exact le_rfl

def Available (f : Observers) :=
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧
      ∃ b, b + 2*i ≤ dimension i ∧ Tests i (out i (f i)) b (δ i)

theorem whole (χ : Noises) (f : Observers) (h : Available f) : Secure χ f := by
  obtain ⟨δ,hd,ht⟩ := h
  refine negligible_of_eventuallyLE ?_ (small hd)
  filter_upwards [ht] with i hi
  obtain ⟨hδ,b,hb,hu⟩ := hi
  exact ENNReal.ofReal_le_ofReal (bound i (χ i) _ hb hδ hu)

theorem original (f : Observers) (h : Available f) : Secure fresh f :=
  whole fresh f h

/-- The public exception can vary with the digit, the level and the slot.
There is no union over the possible values of the private row. -/
def Typical (F : Fun) (b : ℕ) (δ : ℝ) :=
  ∀ (i : Pos) (u : Fin (N+1)) (d : Level), ∀ j : ℕ, d.val ≤ j → j < W →
    Except k F i (levelRow k (i,u) d) j b δ

theorem exceptional (χ : Noises) (f : Observers) {δ : ℕ → ℝ}
    (hd : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (h : ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∃ b, b + 2*i ≤ dimension i ∧
      Typical i (out i (f i)) b (δ i)) : Secure χ f := by
  apply whole χ f
  refine ⟨δ,hd,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨ha,b,hb,hu⟩ := hi
  exact ⟨ha,b,hb,fun r u d j hm hn ↦ near_of_except i _ _ _ _ _ (hu r u d j hm hn)⟩

end

/-! ## Approximation on a block under ordinary binary LWE -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "S" => StoredParity.Circuit.wires k

open DigitSlice (Needed Relevant ActiveBudget)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

variable (T : Finset (Fin (dimension k)))

/-- Choose one of the active rows separately for every digit of every
internal product. Only these particular rows need approximations. -/
def Inside (F : Fun) (b : ℕ) (δ : ℝ) :=
  ∀ c j, j < W → Relevant k T c j → ∃ i, (∀ s, Needed k T s c j → s i = true) ∧
    Near k F i c j b δ

theorem active (F : Fun) {b : ℕ} (hb : b + 2*k ≤ N) {δ : ℝ} (h : Inside k T F b δ) :
    ActiveBudget k T F ((1/2:ℝ)^k + δ) := by
  intro c j hj hc
  obtain ⟨i,hi,ht⟩ := h c j hj hc
  obtain ⟨a,ha,hu⟩ := allowance k F i c j (price k F i c j hb ht)
  exact ⟨a,ha,fun s ↦ ⟨(hu s).1,fun hs ↦ (hu s).2 (hi s hs)⟩⟩

theorem internal (χ : ProbComp R) (P : Polynomial ℕ) {d : ℕ} {ε : ℝ}
    (hp : NativeBlock.Price k χ d ((queryPoly P).eval k) 1 ε) (he : 0 ≤ ε)
    (f : ViewObserver k) (hf : Mixture S f (P.eval k)) (ht : d ≤ T.card)
    {b : ℕ} (hb : b + 2*k ≤ N) {δ : ℝ} (hd : 0 ≤ δ) (h : Inside k T (out k f) b δ) :
    advantage g N pub χ f ≤ total k δ + ε + ε := by
  obtain ⟨a,ha,hu⟩ := DigitSlice.collect_active k T _ (by positivity) (active k T _ hb h)
  exact (DigitSlice.finite k T χ P hp he f hf ht a ha).trans
    (add_le_add (add_le_add hu le_rfl) le_rfl)

def Block (D : ℕ → ℕ) (f : Observers) :=
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧ ∀ᶠ i in atTop, 0 ≤ δ i ∧
    ∃ (U : Finset (Fin (dimension i))) (b : ℕ), D i ≤ U.card ∧ b + 2*i ≤ dimension i ∧
      Inside i U (out i (f i)) b (δ i)

theorem family (χ : Noises) (D : ℕ → ℕ) (P : Polynomial ℕ) (f : Observers)
    (hf : Small f P) (ha : Block D f)
    (hp : ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, 0 ≤ ε i ∧
        NativeBlock.Price i (χ i) (D i) ((queryPoly P).eval i) (Polynomial.eval i 1) (ε i)) :
    Secure χ f := by
  obtain ⟨ε,hε,h⟩ := hp
  obtain ⟨δ,hδ,hd⟩ := ha
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add (small hδ) hε) hε)
  filter_upwards [hd,h] with i hi hu
  obtain ⟨hw,U,b,ht,hb,he⟩ := hi
  rw [Polynomial.eval_one] at hu
  exact ENNReal.ofReal_le_ofReal (internal i U (χ i) P hu.2 hu.1 _ (hf i) ht hb hw he)

theorem fresh_block (hl : Hard dimension) (P : Polynomial ℕ) (f : Observers) (hf : Small f P)
    (ha : Block (fun i ↦ dimension (atRoot i)) f) : Secure fresh f :=
  family fresh _ P f hf ha (NativeResize.pricing hl (queryPoly P) 1)

theorem interval (hl : Hard dimension) :
    ∃ D : ℕ → ℕ, IntervalDepth.Valid D ∧
      ∀ (P : Polynomial ℕ) (f : Observers), Small f P → Block D f → Secure IntervalCover.noise f := by
  obtain ⟨D,h⟩ := IntervalDepth.growing hl
  exact ⟨D,h,fun P f hf ha ↦ family _ D P f hf ha (h.priced (queryPoly P) 1)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitMean

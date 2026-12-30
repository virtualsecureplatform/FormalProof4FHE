import FormalProof4FHE.LWE.GSWOneCircularNoisyWaveBound

/-! # Localized comparison with the same-key public rows intact -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BlockWave
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Finset
open MaskWave WaveEnergy
open FormulaGame (payoff)
open NativeParity (offset)
open NativeBlock (Price)
open NativeInterior (outside)
open NativeHints (address)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open ResponseWave (moved)
open NoisyWave (smear)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "P" => publicSamples k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Body" => (Fin (count k) → ZMod (modulus k))
local notation "offer" => ViewObserver k
local notation "target" => stamp (native k) (publicSamples k)
local notation "idealView" => GSWOneCircular.ideal (native k) N P
local notation "iid" => ProbComp.sampleIID (count k) (fresh k)
local notation "R" => ZMod (modulus k)
local notation "Fn" => HelperEntropy.Observation k → ℝ
local notation "Shift" => Bits (dimension k) → (Fin (count k) → ZMod (modulus k))
local notation "Col" => Fin (count k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "M" => count k
local notation "realView" => GSWOneCircular.real (native k) N P (fresh k)
local notation "S" => StoredParity.Circuit.wires k
local notation "D" => dimension (atRoot k)

/-! ## Only products internal to the free secret block require probes -/

/-- First mask digit to check at each column. Public rows, body
controls, diagonal products and all exterior products are exempt. -/
def level (T : Rows) (c : Col) :=
  match address k c with
  | none => W
  | some (i,j,d) => if i ∈ T ∧ j ∈ T ∧ i ≠ j then d.val else W

theorem relevant (T : Rows) (c : Col) (l : ℕ) (hl : l < W) :
    level k T c ≤ l ↔ DigitSlice.Relevant k T c l := by
  unfold level DigitSlice.Relevant
  cases h : address k c with
  | none => simp [not_le.mpr hl]
  | some a =>
    obtain ⟨i,j,d⟩ := a
    by_cases ht : i ∈ T ∧ j ∈ T ∧ i ≠ j
    · simp [ht]
    simp only [ite_eq_right ht,not_le.mpr hl,false_iff]
    rintro ⟨x,y,e,ha,hx,hy,hne,_⟩
    obtain ⟨rfl,rfl,rfl⟩ := by simpa only [Option.some.injEq,Prod.mk.injEq] using ha
    exact ht ⟨hx,hy,hne⟩

def phase (Z : Move) : Shift := fun s ↦ offset s (Z s)

theorem low (T : Rows) : SelectiveWave.SameLow (level k T)
    (phase k target) (phase k (outside k (fun _ ↦ T))) := by
  intro s
  have hr (c : Col) :
      ∃ b : R, offset s (NativePatch.patch k T (binaryEmbed s)) c = 2^(level k T c)*b := by
    rw [DigitSlice.all_high,IntervalBits.high,level]
    cases h : address k c with
    | none => exact ⟨0,by simp⟩
    | some a =>
      obtain ⟨i,j,d⟩ := a
      by_cases he : IntervalBits.Live k T s i j
      · refine ⟨-1,?_⟩
        simp [he,he.1,he.2.1,he.2.2.1]
      exact ⟨0,by simp [he]⟩
  choose y hy using hr
  refine ⟨y,?_⟩
  rw [phase,NativeInterior.outside_offset k (fun _ ↦ T) s]
  exact congrArg (_ + ·) (funext hy)

noncomputable def prepared (F : Fn) (y : Body) := smear iid (moved F y)

theorem move (F : Fn) (y v : Body) :
    moved (prepared k F y) v = prepared k F (v+y) := by
  rw [prepared,NoisyWave.move]
  refine congrArg (smear iid) (funext fun X ↦ ?_)
  simp only [moved,add_assoc]

theorem clean (F : Fn) (y : Body) :
    (𝔼 X, prepared k F y X) = 𝔼 X, F X := by
  simp only [prepared,smear,← NoisyWave.exchange,SelectiveWave.uniform_move,expectation_const]

theorem ideal_mean (f : offer) : score idealView f = 𝔼 X, payoff k f X := by
  simp only [score,GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,payoff]

theorem real_mean (Z : Move) (s : Ks) (f : offer) (y : Body) :
    score (NativeHints.translated k s (Z s + (0,y))) f =
      𝔼 A, prepared k (payoff k f) y (emit (phase k Z) s A) := by
  rw [← NativeResize.query_fresh]
  have he := FormulaGame.branch k (fresh k) (fun v ↦ Z v+(0,y)) f s
  refine he.trans ?_
  simp only [prepared,smear,NoisyWave.exchange]
  refine expect_congr rfl fun A _ ↦ ?_
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  have hz : offset s ((0,y) : Obs) = y := by simp [offset]
  simp only [emit,phase,moved,NativeMeasure.offset_add,hz,add_assoc]
  rw [add_comm e,add_assoc,add_comm y]

/-! ## Combining the mask estimate with conditional binary LWE -/

/-- A bound uniform over all fixed response translations. -/
def Close (F : Fn) (ε : ℝ) := ∀ y, deviation (phase k target) (prepared k F y) ≤ ε

def Paid (P₀ : Polynomial ℕ) (δ : ℝ) :=
  Price k (fresh k) D ((queryPoly P₀).eval k) 1 δ

def Implements (P₀ : Polynomial ℕ) (F : Fn) :=
  ∃ f : offer, Mixture S f (P₀.eval k) ∧ F = payoff k f

theorem baseline {T : Rows} (ht : D ≤ T.card)
    {P₀ : Polynomial ℕ} {δ : ℝ} (hp : Paid k P₀ δ) (hδ : 0 ≤ δ)
    {F : Fn} (hf : Implements k P₀ F) (y : Body) :
    deviation (phase k (outside k (fun _ ↦ T))) (prepared k F y) ≤ δ := by
  obtain ⟨f,hf,rfl⟩ := hf
  let Z : Move := fun s ↦ outside k (fun _ ↦ T) s + (0,y)
  have hm (s : Ks) : NativeBlock.Few k (NativeResize.query k f ∘ Z) T s 1 := by
    refine ⟨{NativeBlock.row k (NativeResize.query k f (Z s))},by simp,fun v hv ↦ ?_⟩
    have he : Z v = Z s := by
      unfold Z
      rw [NativeInterior.outside_fixed k (fun _ ↦ T) (fun _ _ _ ↦ rfl) s v hv]
    simp only [mem_singleton,Function.comp_apply,he]
  have hu := NativeResize.priced k P₀ hp hδ f hf Z (fun _ ↦ T) (fun _ _ _ ↦ rfl) hm
  have hz : NativeBlock.shortfall k D T = 0 := ite_eq_right (not_lt.mpr ht)
  simp only [hz,expect_const univ_nonempty,add_zero] at hu
  unfold deviation
  simp only [clean,← ideal_mean,← real_mean]
  exact hu

theorem compare {T : Rows} (ht : D ≤ T.card)
    {P₀ : Polynomial ℕ} {δ : ℝ} (hp : Paid k P₀ δ) (hδ : 0 ≤ δ)
    {F : Fn} (hf : Implements k P₀ F) {β : ℝ} (hb : 0 ≤ β)
    (h : ∀ j t, level k T j ≤ t → t < W →
      ∃ U, ∀ y : Body, mass (phase k target) U j t (prepared k F y) ≤ β) :
    Close k F (4*M*W*β + δ) := by
  intro y
  have hq : modulus k = 2^W := by unfold modulus width; rfl
  refine SelectiveWave.lift hq ?_ hb (low k T) ?_
  · intro j t hj hl
    obtain ⟨U,hu⟩ := h j t hj hl
    refine ⟨U,fun v ↦ ?_⟩
    rw [move]
    exact hu _
  intro v
  rw [move]
  exact baseline k ht hp hδ hf _

theorem game {f : offer} {ε : ℝ} (h : Close k (payoff k f) ε) :
    |score realView f - score idealView f| ≤ ε := by
  rw [IntervalDepth.real_law,← expect_const (ι := Ks) univ_nonempty (score idealView f),
    ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ?_
  have hh := h 0
  unfold deviation at hh
  simp only [clean,← ideal_mean,← real_mean,Prod.mk_zero_zero,add_zero] at hh
  simpa only [IntervalDepth.law,NativePublic.run,← NativeResize.query_fresh] using! hh

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockWave

import FormalProof4FHE.LWE.GSWOneCircularDigitSliceEnergy

/-! # Rank and communication bounds on single mask digits -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitSlice
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open GSWQuadraticPreimageGSW
open NativeParity (offset offset_run)
open NativeHints (address response)
open NativeInterior (outside)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open IntervalBits (frame mass translate out)
open NativeDiagonal (parseval)
open NativeMeasure (countAt parity)

/-! ## Rank and interactive tests with the entire mask matrix as shared data -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Raw" => HelperEntropy.Observation k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "S" => StoredParity.Circuit.wires k

local notation "Rows" => Bits (dimension k) → Bits (dimension k) → ℝ
open NativeDiagonal (energy energy_mean energy_sub energy_rank)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
variable (T : Finset (Fin (dimension k)))

def Fits (F : Fun) (b : ℕ) :=
  ∀ c l, l < W → Relevant k T c l → Flat k F c l ((2:ℝ)^b)

def Rank (F : Fun) (b : ℕ) :=
  ∀ c l, l < W → Relevant k T c l → ∀ A y, (Matrix.of (face k F c l A y)).rank ≤ 2^b

theorem unit (f : ViewObserver k) (X : Raw) : |out k f X| ≤ 1 := by
  unfold out
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one |>.trans_eq ENNReal.toReal_one

theorem via_rank (f : ViewObserver k) {b : ℕ} (h : Rank k T (out k f) b) :
    Fits k T (out k f) b := by
  intro c l hl hr A y
  have hrank := Nat.cast_le (α := ℝ) |>.mpr (h c l hl hr A y)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hrank
  refine (energy_rank (face k (out k f) c l A y) ?_).trans hrank
  intro s x
  unfold face
  exact unit k f _

/-- The public base A determines the protocol. Only the responses and a
binary increment to a *single* mask column are its private inputs. -/
def Interactive (F : Fun) (b : ℕ) :=
  ∀ c l, l < W → Relevant k T c l → ∀ A : Mask,
    NativeSparse.Random 1 b (fun (y : Body) (x : Ks) ↦
      F (A + maskAt k c ((2:R)^l • (binaryEmbed x : V)),y))

theorem via_protocol (F : Fun) {b : ℕ} (h : Interactive k T F b) :
    Fits k T F b := by
  intro c l hl hr A y
  exact NativeDiagonal.random_energy ((h c l hl hr A).pull y id)

noncomputable def residual :=
  (count k:ℝ) * (2 * ((W:ℝ)*((1/2:ℝ)^k)))

theorem small : negligible (fun i ↦ ENNReal.ofReal (residual i)) := by
  have h := scaled rowPolynomial (scaled 2 (scaled ((Polynomial.X+1)^2)
    DiscreteGaussianTail.half_pow_negligible))
  refine negligible_of_le ?_ h
  intro i
  rw [residual,rowPolynomial_eval,Polynomial.eval_ofNat,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Nat.cast_ofNat]
  exact le_rfl

theorem bound (χ : ProbComp R) (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k χ d ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : Mixture S f (P.eval k)) (ht : d ≤ T.card)
    {b : ℕ} (hb : b + 2*k ≤ N) (h : Fits k T (out k f) b) :
    advantage g N pub χ f ≤ residual k + δ + δ := by
  obtain ⟨a,ha,hu⟩ := collect k T _ (by positivity) (budget k T _ hb h)
  exact (finite k T χ P hp hδ f hf ht a ha).trans
    (add_le_add (add_le_add hu le_rfl) le_rfl)

end

/-! ## A near-full communication bound only on selected mask digits -/

section

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
abbrev Observers := ∀ i, ViewObserver i
abbrev Noises := ∀ i, ProbComp (ZMod (modulus i))

def Secure (χ : Noises) (f : Observers) :=
  negligible (fun i ↦ ENNReal.ofReal
    (advantage (native i) (dimension i) (publicSamples i) (χ i) (f i)))

def Available (D : ℕ → ℕ) (f : Observers) :=
  ∀ᶠ i in atTop, ∃ (T : Finset (Fin (dimension i))) (b : ℕ),
    D i ≤ T.card ∧ b + 2*i ≤ dimension i ∧ Fits i T (out i (f i)) b

def Talks (D : ℕ → ℕ) (f : Observers) :=
  ∀ᶠ i in atTop, ∃ (T : Finset (Fin (dimension i))) (b : ℕ),
    D i ≤ T.card ∧ b + 2*i ≤ dimension i ∧ Interactive i T (out i (f i)) b

def Ranks (D : ℕ → ℕ) (f : Observers) :=
  ∀ᶠ i in atTop, ∃ (T : Finset (Fin (dimension i))) (b : ℕ),
    D i ≤ T.card ∧ b + 2*i ≤ dimension i ∧ Rank i T (out i (f i)) b

theorem Talks.fits {D : ℕ → ℕ} {f : Observers} (h : Talks D f) : Available D f := by
  filter_upwards [h] with i hi
  obtain ⟨T,b,ht,hb,hf⟩ := hi
  exact ⟨T,b,ht,hb,via_protocol i T _ hf⟩

theorem Ranks.fits {D : ℕ → ℕ} {f : Observers} (h : Ranks D f) : Available D f := by
  filter_upwards [h] with i hi
  obtain ⟨T,b,ht,hb,hf⟩ := hi
  exact ⟨T,b,ht,hb,via_rank i T _ hf⟩

theorem family (χ : Noises) (D : ℕ → ℕ) (P : Polynomial ℕ) (f : Observers)
    (hf : Small f P) (ha : Available D f)
    (hp : ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, 0 ≤ ε i ∧
        Price i (χ i) (D i) ((queryPoly P).eval i) (Polynomial.eval i 1) (ε i)) :
    Secure χ f := by
  obtain ⟨ε,hε,h⟩ := hp
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add small hε) hε)
  filter_upwards [ha,h] with i hi hu
  obtain ⟨T,b,ht,hb,he⟩ := hi
  rw [Polynomial.eval_one] at hu
  exact ENNReal.ofReal_le_ofReal (bound i T (χ i) P hu.2 hu.1 _ (hf i) ht hb he)

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (f : Observers) (hf : Small f P)
    (ha : Available (fun i ↦ dimension (atRoot i)) f) : Secure fresh f :=
  family fresh _ P f hf ha (NativeResize.pricing hl (queryPoly P) 1)

theorem interactive (hl : Hard dimension) (P : Polynomial ℕ) (f : Observers) (hf : Small f P)
    (ha : Talks (fun i ↦ dimension (atRoot i)) f) : Secure fresh f :=
  original hl P f hf ha.fits

theorem rank (hl : Hard dimension) (P : Polynomial ℕ) (f : Observers) (hf : Small f P)
    (ha : Ranks (fun i ↦ dimension (atRoot i)) f) : Secure fresh f :=
  original hl P f hf ha.fits

theorem interval (hl : Hard dimension) :
    ∃ D : ℕ → ℕ, IntervalDepth.Valid D ∧
      ∀ (P : Polynomial ℕ) (f : Observers), Small f P → Available D f → Secure IntervalCover.noise f := by
  obtain ⟨D,h⟩ := IntervalDepth.growing hl
  exact ⟨D,h,fun P f hf ha ↦ family _ D P f hf ha (h.priced (queryPoly P) 1)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitSlice

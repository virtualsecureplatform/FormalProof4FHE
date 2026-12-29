import FormalProof4FHE.LWE.GSWOneCircularUpperChoiceComparison

/-! # Choosing the entire upper table after reading the ordinary sample -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UpperChoice
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open RoundTriangle (Report maskWidth tail)
open Sketch (accept)
open VectorOnly (useRange)
open RoundCarry (first carry view)

open GSWQuadraticPreimageGSW
open RepeatedTests (both joint)
open RoundCarry (pack)
open RoundTriangle (fill)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Polynomially many replacements selected using the entire sample -/

section

variable (u : AnchoredHint.Range)
local notation "f" => useRange u
local notation "keys" i:arg => Bits (DimFamily.len (useRange u) i)
local notation "wire" i:arg => RoundCarry.signals (useRange u) i
local notation "judge" i:arg D:arg => RoundCarry.observer (useRange u) i D

local notation "coin" i:arg => Coins (useRange u) i
local notation "diff" i:arg D:arg Z:arg s:arg r:arg => error (useRange u) i D Z s r
local notation "bad" i:arg F:arg => bias (useRange u) i F
local notation "change" i:arg => RoundCarry.Input (useRange u) i → RoundCarry.Input (useRange u) i

theorem estimate (hl : Hard u.dim) (P Q : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (D : ViewObserver i) (Z : change i),
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        Builds (wire i) (pull Z (wire i)) (Q.eval i) → Keeps f i Z →
        (𝔼 s, 𝔼 r, diff i D Z s r) ≤ ε i := by
  let B := Q + NativeTriangle.budget P
  obtain ⟨ε,he,h⟩ := RoundCarry.estimate u hl B 1
  obtain ⟨δ,hd,h'⟩ := RoundCarry.estimate u hl (B+B+1) 1
  refine ⟨fun i ↦ Real.sqrt (δ i + (ε i + ε i) + fee f i),?_,?_⟩
  · apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
      (negligible_ofReal_add hd (negligible_ofReal_add he he)) (fee_small f))
    filter_upwards [smaller] with i hi
    generalize δ i + (ε i + ε i) + fee f i = t
    rcases le_total 0 t with ha|ha
    · rw [Real.sq_sqrt ha]
    simp [Real.sqrt_eq_zero_of_nonpos ha]
  filter_upwards [h,h',smaller] with i hi hv hk
  intro D Z hD hz hp
  let Y := (judge i D) ∘ Z
  have hY : Mixture (wire i) Y (B.eval i) := gates f i hk P Q D hD Z hz
  have h₁ : bad i Y ≤ ε i := hi Unit (by simp) (fun _ ↦ ()) (fun _ ↦ Y) (fun _ ↦ hY)
  rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one] at hv
  have h₂ : bad i (both Y Y) ≤ δ i := hv Unit (by simp) (fun _ ↦ ())
    (fun _ ↦ both Y Y) (fun _ ↦ joint hY hY)
  refine Real.le_sqrt_of_sq_le ((finite f i hk D hp).trans (add_le_add ?_ le_rfl))
  rw [two_mul]
  exact add_le_add h₂ (add_le_add h₁ h₁)

theorem menu (hl : Hard u.dim) (P Q J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L] [Nonempty L], Fintype.card L ≤ J.eval i →
        ∀ (z : (keys i) → (coin i) → L) (D : L → ViewObserver i) (Z : L → change i),
          (∀ l, Mixture (StoredParity.Circuit.wires i) (D l) (P.eval i)) →
          (∀ l, Builds (wire i) (pull (Z l) (wire i)) (Q.eval i)) →
          (∀ l, Keeps f i (Z l)) →
          (𝔼 s, 𝔼 r, diff i (D (z s r)) (Z (z s r)) s r) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := estimate u hl P Q
  refine ⟨fun i ↦ ((J.eval i:ℕ):ℝ)*ε i,scaled J he,?_⟩
  filter_upwards [h] with i hi
  intro L hL hN hj z D Z hd hz hp
  exact ChosenCorrection.choice hj z (fun l ↦ error f i (D l) (Z l))
    (fun _ _ _ ↦ abs_nonneg _) (fun l ↦ hi _ _ (hd l) (hz l) (hp l))

end

/-! ## Using ordinary rounded rows alone to supply the upper input -/

section

variable (m : DimFamily) (k : ℕ)
local notation "v" => 2^(scale k + atRoot k)
local notation "u" => 2^(width k - (scale k + atRoot k))
local notation "l" => 2^(width k - maskWidth k)
local notation "DType" => ViewObserver k

local notation "z" => 2^(tail k)

local notation "Pair" => RoundCarry.Input m k
local notation "keys" => Bits (m.len k)
local notation "judge" => RoundCarry.observer m k
local notation "uniform" D:arg => score (GSWOneCircular.ideal (native k) (dimension k)
  (publicSamples k)) D
local notation "Wire" => RoundCarry.signals m k
local notation "lower" => Recycle.Table (Recycle.Vec (2^(tail k + (scale k + atRoot k))) (m.len k))
  (Nat.choose (m.len k) 2)

local notation "Lower" => Report (2^(tail k + (scale k + atRoot k))) (2^(scale k + atRoot k)) (m.len k)
local notation "Upper" => BatchTranscript (ZMod (2^(scale k + atRoot k))) (m.len k)
  (Nat.choose (m.len k) 2)
local notation "hi" => RoundTriangle.wires (2^(scale k + atRoot k)) (2^(scale k + atRoot k)) (m.len k)
  (scale k+atRoot k) (scale k+atRoot k)

abbrev Rule := Lower → Upper
def provide (U : Rule m k) (Y : Pair) : Pair := (Y.1,U Y.1)
def Ready (U : Rule m k) (n : ℕ) :=
  Builds Wire (pull (fun Y : Pair ↦ U Y.1) hi) n

theorem supply {U : Rule m k} {n : ℕ} (h : Ready m k U n) :
    Builds Wire (pull (provide m k U) Wire) n := by
  rw [pull,RoundCarry.signals,RoundCarry.wires,Set.image_union,← zero_add n]
  apply Builds.parallel
  · apply Builds.wires
    rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
    exact Or.inl ⟨f,hf,rfl⟩
  refine h.series (n := 0) (Builds.wires ?_) |>.budget (Nat.add_zero n).le
  rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
  exact ⟨f,hf,rfl⟩

theorem fixed (Y : Upper) : Ready m k (fun _ ↦ Y) 0 := by
  have ht := (Builds.constant Wire true).parallel (Builds.constant Wire false)
  refine ht.series (n := 0) (Builds.wires ?_)
  rintro _ ⟨f,_,rfl⟩
  change (fun _ : Pair ↦ f Y) ∈ _
  cases f Y <;> simp

def bottom (s : keys) (X : lower) : Lower := (rows X,first z v s (rows X))

noncomputable def lowerError (D : DType) (U : Rule m k) (s : keys) (X : lower) :=
  |accept (judge D (bottom m k s X,U (bottom m k s X))) - uniform D|

theorem reduce_mean (D : DType) (U : Rule m k) (s : keys) :
    (𝔼 r₀, error m k D (provide m k U) s r₀) = 𝔼 X, lowerError m k D U s X := by
  rw [NativePad.avg_prod]
  apply Finset.expect_congr rfl
  intro X _
  exact Finset.expect_const Finset.univ_nonempty (lowerError m k D U s X)

end

section

variable (u : AnchoredHint.Range)
local notation "f" => useRange u
local notation "keys" i:arg => Bits (DimFamily.len (useRange u) i)

local notation "output" i:arg => Rule (useRange u) i
local notation "mask" i:arg => Recycle.Table
  (Recycle.Vec (2^(tail i + (scale i + atRoot i))) (DimFamily.len (useRange u) i))
  (Nat.choose (DimFamily.len (useRange u) i) 2)

theorem lower_only (hl : Hard u.dim) (P Q J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L] [Nonempty L], Fintype.card L ≤ J.eval i →
        ∀ (z : (keys i) → (mask i) → L) (D : L → ViewObserver i) (U : L → output i),
          (∀ l, Mixture (StoredParity.Circuit.wires i) (D l) (P.eval i)) →
          (∀ l, Ready f i (U l) (Q.eval i)) →
          (𝔼 s, 𝔼 X, lowerError f i (D (z s X)) (U (z s X)) s X) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := estimate u hl P Q
  refine ⟨fun i ↦ ((J.eval i:ℕ):ℝ)*ε i,scaled J he,?_⟩
  filter_upwards [h] with i hi
  intro L hL hN hj z D U hd hz
  refine ChosenCorrection.choice hj z (fun l ↦ lowerError f i (D l) (U l))
    (fun _ _ _ ↦ abs_nonneg _) (fun l ↦ ?_)
  have ht := hi _ _ (hd l) (supply f i (hz l)) (fun _ ↦ rfl)
  simpa only [reduce_mean] using ht

end

end FormalProof4FHE.LWE.GSWOneCircular.UpperChoice

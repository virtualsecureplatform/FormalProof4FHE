import FormalProof4FHE.LWE.GSWOneCircularParityFormulaApproximation

/-! # Reusable GSW circular security for stored parity formulas -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ParityStored
open Finset

open MajorityBasis (Degree input)
open MajorityAgreement (parity)
open MajorityTransfer (Fits)
open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Extrapolate (score)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalDepth (law real_law zero_law)
open DigitSlice (Observers)
open PolynomialBatch (field)
open PolynomialStored (Exact lottery fixed_score)
open BinaryProbe (err miss)
open ParityFormula (Formula fee)
open Tangent.Clique.Direct.Reorder.Block.Fixed (total expand)

/-! ## A common binary polynomial for both security experiments -/

section
variable {X : Type} [Fintype X] {S : Signals X} {r d l : ℕ}

noncomputable def mass (P : ProbComp X) (x : X) : ℝ := Pr[= x | P].toReal

def pureTest (f : X → Bool) : X → ProbComp Bool := fun x ↦ pure (f x)

theorem delta (a b : Bool) :
    |Sketch.accept (pure a) - Sketch.accept (pure b)| = miss (field a) (field b) := by
  cases a <;> cases b <;> norm_num [Sketch.accept,probOutput_pure,BinaryProbe.miss,PolynomialBatch.field]

theorem cost (P : ProbComp X) (f g : X → Bool) :
    |score P (pureTest f) - score P (pureTest g)| ≤
      err (mass P) (field ∘ f) (field ∘ g) := by
  rw [expand,expand,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun x _ ↦ ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact le_of_eq (congrArg (mass P x * ·) (delta (f x) (g x)))

theorem approximate (P Q : ProbComp X) (hr : 1 ≤ r) {f : X → Bool} (hf : Formula S l d f) :
    ∃ g, Exact S (r^d) g ∧
      |score P (pureTest f) - score Q (pureTest f)| ≤
        |score P (pureTest g) - score Q (pureTest g)| + 2*fee l d r := by
  let w := fun x ↦ mass P x + mass Q x
  have hw (x) : 0 ≤ w x := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  obtain ⟨g,hg,he⟩ := ParityFormula.boolean hw hr hf
  have hs : (∑ x, w x) = 2 := by
    simp only [w,mass,sum_add_distrib,total]
    norm_num
  rw [hs] at he
  have h : |score P (pureTest f) - score P (pureTest g)| +
      |score Q (pureTest f) - score Q (pureTest g)| ≤ 2*fee l d r := by
    refine (add_le_add (cost P f g) (cost Q f g)).trans ?_
    simpa only [BinaryProbe.err,w,add_mul,sum_add_distrib] using he
  refine ⟨g,hg,?_⟩
  linarith [abs_sub_le (score P (pureTest f)) (score P (pureTest g)) (score Q (pureTest f)),
    abs_sub_le (score P (pureTest g)) (score Q (pureTest g)) (score Q (pureTest f)),
    abs_sub_comm (score Q (pureTest f)) (score Q (pureTest g))]

theorem reduce (P Q : ProbComp X) (hr : 1 ≤ r)
    {D : X → ProbComp Bool} (h : lottery (Formula S l d) D) :
    ∃ F, lottery (Exact S (r^d)) F ∧
      |score P D - score Q D| ≤ |score P F - score Q F| + 2*fee l d r := by
  obtain ⟨f,hf,he⟩ := PolynomialStored.best h P Q
  obtain ⟨g,hg,hb⟩ := approximate P Q hr hf
  exact ⟨_,PolynomialStored.single hg,he.trans hb⟩

end

/-! ## A finite parity formula bound on all stored GSW columns -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "Q" => modulus k
local notation "Ks" => Bits (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "view" => StoredView (native k) (dimension k) (publicSamples k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" r:arg => UniformInterval.sample (modulus k) r (retries k)

variable (R : ℕ) {l d r : ℕ}

theorem bound (P Q' : Ks → ProbComp (view)) (D : Ks → offer) (hr : 1 ≤ r)
    (h : ∀ s, lottery (Formula wire l d) (D s)) {ε : ℝ}
    (hb : ∀ F : Ks → offer, (∀ s, lottery (Exact wire (r^d)) (F s)) →
      (𝔼 s, |score (P s) (F s) - score (Q' s) (F s)|) ≤ ε) :
    (𝔼 s, |score (P s) (D s) - score (Q' s) (D s)|) ≤ ε + 2*fee l d r := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  choose F hF he using fun s ↦ reduce (P s) (Q' s) hr (h s)
  refine (expect_le_expect fun s _ ↦ he s).trans ?_
  rw [expect_add_distrib,expect_const univ_nonempty]
  exact add_le_add_left (hb F hF) _

theorem between (hk : 80 ≤ k) (hr : 1 ≤ r) (hd : Fits (r^d) (K/128))
    (Y Z : Move) (D : Ks → offer) (h : ∀ s, lottery (Formula wire l d) (D s)) :
    (𝔼 s, |law k (µ R) Y s (D s) - law k (µ R) Z s (D s)|) ≤
      PolynomialGap.charge k R + 2*fee l d r := by
  simp only [← fixed_score]
  refine bound k _ _ D hr h ?_
  intro F hf
  simp only [fixed_score]
  exact PolynomialStored.between k R hk hd Y Z F hf

theorem uniform (hk : 80 ≤ k) (hr : 1 ≤ r) (hd : Fits (r^d) (K/128))
    (Z : Move) (D : Ks → offer) (h : ∀ s, lottery (Formula wire l d) (D s)) :
    (𝔼 s, |law k (µ R) Z s (D s) - score fair (D s)|) ≤
      PolynomialGap.charge k R + 2*fee l d r := by
  simp only [← fixed_score]
  refine bound k _ (fun _ ↦ fair) D hr h ?_
  intro F hf
  simp only [fixed_score]
  exact PolynomialStored.uniform k R hk hd Z F hf

theorem advantage_le (hk : 80 ≤ k) (hr : 1 ≤ r) (hd : Fits (r^d) (K/128))
    (D : offer) (h : lottery (Formula wire l d) D) :
    advantage g N pub (µ R) D ≤ PolynomialGap.charge k R + 2*fee l d r := by
  change |score (GSWOneCircular.real g N pub (µ R)) D -
    score (GSWOneCircular.zero g N pub (µ R)) D| ≤ _
  rw [real_law,zero_law,← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (between k R hk hr hd mark 0 (fun _ ↦ D) (fun _ ↦ h))

end

/-! ## Degree and error criteria with varying fan-in and depth -/

section

def FitsFamily (l d r : ℕ → ℕ) : Prop :=
  (∀ᶠ i in atTop, 1 ≤ r i ∧ Fits ((r i)^(d i)) ((i+1)/128)) ∧
    negligible (fun i ↦ ENNReal.ofReal (fee (l i) (d i) (r i)))

variable {R l d r : ℕ → ℕ}

theorem small (hr : ∀ᶠ i in atTop, radius i ≤ R i) (h : FitsFamily l d r) :
    negligible (fun i ↦ ENNReal.ofReal
      (PolynomialGap.charge i (R i) + 2*fee (l i) (d i) (r i))) := by
  simpa only [two_mul] using
    negligible_ofReal_add (PolynomialGap.small hr) (negligible_ofReal_add h.2 h.2)

theorem criterion (hr : ∀ᶠ i in atTop, radius i ≤ R i) (h : FitsFamily l d r) (D : Observers)
    (hD : ∀ᶠ i in atTop, lottery (Formula (wires i) (l i) (d i)) (D i)) :
    DigitSlice.Secure (fun i ↦ UniformInterval.sample (modulus i) (R i) (retries i)) D := by
  refine negligible_of_eventuallyLE ?_ (small hr h)
  filter_upwards [eventually_ge_atTop 80,h.1,hD] with i hi he hf
  exact ENNReal.ofReal_le_ofReal (advantage_le i (R i) hi he.1 he.2 _ hf)

theorem informed (hr : ∀ᶠ i in atTop, radius i ≤ R i) (h : FitsFamily l d r)
    (D : ∀ i, Bits (dimension i) → ViewObserver i)
    (hD : ∀ᶠ i in atTop, ∀ s, lottery (Formula (wires i) (l i) (d i)) (D i s))
    (Z : ∀ i, Bits (dimension i) → HelperEntropy.Observation i) :
    negligible (fun i ↦ ENNReal.ofReal (𝔼 s, |law i
      (UniformInterval.sample (modulus i) (R i) (retries i)) (Z i) s (D i s) -
      score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (D i s)|)) := by
  refine negligible_of_eventuallyLE ?_ (small hr h)
  filter_upwards [eventually_ge_atTop 80,h.1,hD] with i hi he hf
  exact ENNReal.ofReal_le_ofReal (uniform i (R i) hi he.1 he.2 _ _ hf)

end

/-! ## One-circular security against randomized AC⁰[2] on the complete stored key -/

section

open BooleanRestriction (depthBound depth_lower depth_space depth_negligible)

theorem fits_of_space {z d k : ℕ} (hz : 1 ≤ z) (h : (128*1024^2)*z^(4*d+1) ≤ k+1) :
    Fits (z^d) ((k+1)/128) := by
  unfold MajorityTransfer.Fits
  apply le_trans _ (Nat.le_succ _)
  rw [Nat.le_div_iff_mul_le (by decide)]
  calc
    _ = (128*1024^2)*z^(4*d) := by
      rw [mul_pow,← pow_mul,← pow_mul,show d*(2*2) = 4*d by omega]
      ring
    _ ≤ (128*1024^2)*z^(4*d+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hz (Nat.le_succ _))
    _ ≤ _ := h

theorem constant_depth (B : Polynomial ℕ) (d : ℕ) :
    FitsFamily (fun i ↦ B.eval i) (fun _ ↦ d) (depthBound (4*d)) := by
  constructor
  · filter_upwards [depth_space (4*d) (128*1024^2)] with i hi
    have hz : 1 ≤ depthBound (4*d) i := le_trans (by decide : 1 ≤ 2) (depth_lower _ _)
    exact ⟨hz,fits_of_space hz hi⟩
  simpa [ParityFormula.fee] using scaled ((B+1)^d) (depth_negligible (4*d))

/-- Mixtures of constant-depth parity formulas with polynomial fan-in.
Depth counts layers of unbounded gates. Every input can use the full
stored signal set, including the public samples. -/
def AC0Parity (D : Observers) : Prop :=
  ∃ (B : Polynomial ℕ) (d : ℕ), ∀ᶠ i in atTop,
    lottery (Formula (wires i) (B.eval i) d) (D i)

theorem secure {R : ℕ → ℕ} (hr : ∀ᶠ i in atTop, radius i ≤ R i) (D : Observers) (h : AC0Parity D) :
    DigitSlice.Secure (fun i ↦ UniformInterval.sample (modulus i) (R i) (retries i)) D := by
  obtain ⟨B,d,hB⟩ := h
  exact criterion hr (constant_depth B d) D hB

theorem original : Operational.Reusable fresh ∧
    ∀ D : Observers, AC0Parity D → DigitSlice.Secure fresh D :=
  ⟨Operational.native_correct,secure (Eventually.of_forall PolynomialStored.native_large)⟩

theorem family : Operational.Reusable IntervalCover.noise ∧
    ∀ D : Observers, AC0Parity D → DigitSlice.Secure IntervalCover.noise D :=
  ⟨Operational.interval_correct,secure PolynomialGap.large⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ParityStored

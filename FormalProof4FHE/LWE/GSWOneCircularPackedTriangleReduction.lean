import FormalProof4FHE.LWE.GSWOneCircularPackedTriangleEquations

/-! # Fresh circular security and a packed table at the original modulus -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PackedTriangle
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open GSWQuadraticPreimageGSW
open NativeTriangle (test)
open NativeBias (uniform_average iid_average)
open RoundTriangle (maskWidth tail)
open WordPacking (slice select masks)

/-! ## Legal layouts for packed LWE at the original modulus -/

section

variable (m : DimFamily) (k : ℕ)
local notation "ok" => atRoot k ≤ k
local notation "d" => m.len k
local notation "T" => Nat.choose (m.len k) 2
local notation "W" => width k
local notation "q" => modulus k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "r" => scale k + atRoot k
local notation "w" => maskWidth k
local notation "v" => 2^(scale k + atRoot k)
local notation "p" => 2^(maskWidth k)
local notation "b" => scale k + atRoot k + tail k
local notation "a" => width k - (scale k + atRoot k)
local notation "E" => NativeTriangle.split m k
local notation "DType" => ViewObserver k
local notation "mu" => fresh k
local notation "S" => StoredParity.Circuit.wires k

local notation "simple" => batch (2^(maskWidth k)) (m.len k) (Nat.choose (m.len k) 2) (maskWidth k)

local notation "extra" U:arg => 2^(width k - maskWidth k * U)
local notation "wide" R:arg => BatchTranscript (ZMod (modulus k)) (m.len k) R
local notation "Wires" R:arg => batch (modulus k) (m.len k) R (width k)
local notation "observer₀" D:arg => NativeTriangle.reader («p» := 2^(maskWidth k)) (NativeTriangle.split m k)
  (native k) (publicSamples k) (width k - (scale k+atRoot k)) D (2^(width k-maskWidth k))
  (2^(width k-(scale k+atRoot k))) (2^(scale k+atRoot k)) (wideRadius k) (retries k)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

structure Plan where
  samples : ℕ
  depth : ℕ
  slots : Fin T ↪ Fin samples × Fin depth
  tag : Bits d → Fin samples → ZMod q

def Ready (X : Plan m k) := w * X.depth ≤ W ∧ Matches p b X.slots X.tag

abbrev Input (X : Plan m k) := wide X.samples
def signals (X : Plan m k) : Signals (Input m k X) := Wires X.samples

def game (X : Plan m k) : ProbComp (Input m k X) := source (narrow k) X.tag

def observer (X : Plan m k) (D : DType) : Input m k X → ProbComp Bool :=
  (observer₀ D) ∘ slice p X.slots

noncomputable def bias (X : Plan m k) (F : Input m k X → ProbComp Bool) :=
  |score (game m k X) F - score ($ᵗ Input m k X) F|

theorem factor {X : Plan m k} (h : Ready m k X) : q = p^X.depth * extra X.depth := by
  rw [show q = 2^W by unfold modulus; rfl,← pow_mul,← pow_add,Nat.add_sub_of_le h.1]

theorem room : ∀ᶠ i in atTop, m.len i + narrowPrecision i + 2 ≤ 2^(tail i) := by
  let poly : Polynomial ℕ := size + (Polynomial.X+1)^4 + 2
  have hg : Tendsto tail atTop atTop := by
    rw [tendsto_atTop]
    intro n
    filter_upwards [Mini.Remix.grows.eventually (eventually_ge_atTop (2*n))] with i hi
    rw [RoundTriangle.twice] at hi
    omega
  filter_upwards [hg.eventually (eventually_polynomial_lt (poly.comp (Polynomial.X^2)))]
    with i hi
  rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X] at hi
  have hv : i ≤ tail i ^ 2 := by rw [sq]; exact (Nat.lt_succ_sqrt i).le
  refine le_trans ?_ ((Mini.Remix.poly_mono poly hv).trans hi.le)
  simp only [poly,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat,size_eq]
  exact Nat.add_le_add_right (Nat.add_le_add_right (m.upper i) _) _

theorem efficient (hk : ok) (X : Plan m k) (h : Ready m k X)
    (P : Polynomial ℕ) (D : DType) (hd : Mixture S D (P.eval k)) :
    Mixture (signals m k X) (observer m k X D) ((NativeTriangle.budget P).eval k) := by
  obtain ⟨hr,hs,hu⟩ := RoundTriangle.fits k hk
  obtain ⟨I,hI,z₀,f,hz,ht,hf,he⟩ := NativeTriangle.randomized E g pub a
    (show q = 2^W by unfold modulus; rfl) (show p = 2^w from rfl)
    (show v = 2^r from rfl) rfl rfl (RoundTriangle.large k hk) (NativeTriangle.split_large k hk)
    hr (hs.trans hu) mu (NativeTriangle.exterior m k P D hd)
  have hy : Mixture simple (observer₀ D) ((NativeTriangle.budget P).eval k) :=
    ⟨I,hI,z₀,f,hz,ht,fun i ↦ (hf i).budget (NativeTriangle.gate_bound m k hk P),he⟩
  rw [← zero_add ((NativeTriangle.budget P).eval k)]
  exact NativeCoupled.compose _ (WordPacking.cost rfl h.1 X.slots) hy

end

/-! ## Comparing the packed game to the complete freshly sampled GSW view -/

section

variable (m : DimFamily) (k : ℕ)
local notation "ok" => atRoot k ≤ k
local notation "d" => m.len k
local notation "M" => count k
local notation "N" => dimension k
local notation "rad" => wideRadius k
local notation "retry" => retries k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "v" => 2^(scale k + atRoot k)
local notation "u" => 2^(width k - (scale k + atRoot k))
local notation "B" => 2^(tail k)
local notation "a" => width k - (scale k + atRoot k)
local notation "C" => Recycle.cost (Nat.choose (m.len k) 2) (count k)
local notation "H" => Recycle.Col (2^(scale k+atRoot k)) (m.len k)
local notation "E" => NativeTriangle.split m k
local notation "DType" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "adv" D:arg => advantage (native k) (dimension k) (publicSamples k) (fresh k) D
local notation "mu" => fresh k

local notation "reduce" => Restriction.reduce (NativeTriangle.split m k) (native k) (publicSamples k)
local notation "K" => NativeTriangle.correction (NativeTriangle.split m k) (native k) (publicSamples k)
  (width k - (scale k + atRoot k)) (2^(width k - maskWidth k))

local notation "delta" => narrowPrecision k

theorem finite (hk : ok) (hE : d + delta + 2 ≤ B) (X : Plan m k) (h : Ready m k X)
    (D : DType) :
    |adv D - bias m k X (observer m k X D)| ≤
      RoundTriangle.cost m k + NativeTriangle.baseline k D := by
  let F := reduce D
  have hr : |score (GSWOneCircular.real g N pub mu) D -
      score (game m k X) (observer m k X D)| ≤ NativeTriangle.realCost v u d M rad retry B a := by
    rw [abs_sub_comm]
    unfold score fresh
    rw [← probOutput_congr rfl (Core.block_law E g pub rad retry D)]
    exact real E g pub a (RoundTriangle.split k) (NativeTriangle.split_large k hk)
      (RoundTriangle.large k hk) (RoundTriangle.power k hk) (pow_dvd_pow 2 (Nat.le_add_right _ _))
      rfl rad retry B (RoundTriangle.scales k hk) (factor m k h) X.slots X.tag h.2 hE (narrow k)
      (narrow_support_bound k) F
  have hu : |score ($ᵗ Input m k X) (observer m k X D) - score fair D| ≤ C (Fintype.card H) := by
    unfold score
    rw [← probOutput_congr rfl (Core.uniform_law E g pub D)]
    exact PackedTriangle.fair g pub (RoundTriangle.split k) (NativeTriangle.split_large k hk)
      (factor m k h) X.slots rad retry K F
  rw [RoundTriangle.cost,add_assoc]
  exact (SingleScale.compare_five _ (game m k X >>= observer m k X D)
    (($ᵗ Input m k X) >>= observer m k X D) (fair >>= D) _).trans
      (add_le_add hr (add_le_add hu le_rfl))

end

section

variable (m : DimFamily) (X : ∀ i, Plan m i) (hx : ∀ᶠ i in atTop, Ready m i (X i))

include hx

theorem close (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal
      |advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i) -
        bias m i (X i) (observer m i (X i) (D i))|) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (RoundTriangle.cost_small m)
    (NativeFlip.zero_to_ideal hl P D hd))
  filter_upwards [smaller,room m,hx] with i hi he h
  exact ENNReal.ofReal_le_ofReal (finite m i hi he (X i) h (D i))

theorem circular_iff (hl : Hard dimension) : Circular ↔
    ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (bias m i (X i) (observer m i (X i) (D i)))) := by
  constructor
  · intro hc P D hd
    refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd) (close m X hx hl P D hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_iff_le_add'.mp
    rw [abs_sub_comm]
    exact le_abs_self _
  intro hc P D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd) (close m X hx hl P D hd))
  intro i
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

theorem sufficient (hl : Hard dimension)
    (hs : ∀ (P : Polynomial ℕ) (F : ∀ i, Input m i (X i) → ProbComp Bool),
      (∀ᶠ i in atTop, Mixture (signals m i (X i)) (F i) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (bias m i (X i) (F i)))) : Circular := by
  apply (circular_iff m X hx hl).mpr
  intro P D hd
  refine hs (NativeTriangle.budget P) (fun i ↦ observer m i (X i) (D i)) ?_
  filter_upwards [smaller,hx] with i hi h
  exact efficient m i hi (X i) h P (D i) (hd i)

end

end FormalProof4FHE.LWE.GSWOneCircular.PackedTriangle

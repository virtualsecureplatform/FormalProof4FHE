import FormalProof4FHE.LWE.GSWOneCircularRoundTriangleRounded

/-! # A two-width learning with rounding game for fresh GSW keys -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RoundTriangle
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

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open GSWQuadraticPreimageGSW

open Mini.Remix (square_bound)
open NativeBias (uniform_average)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

/-! ## A finite reduction to the rounded table with no auxiliary input -/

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
local notation "r" => scale k + atRoot k
local notation "v" => 2^(scale k + atRoot k)
local notation "u" => 2^(width k - (scale k + atRoot k))
local notation "p" => 2^(maskWidth k)
local notation "B" => 2^(tail k)
local notation "b" => scale k + atRoot k + tail k
local notation "a" => width k - (scale k + atRoot k)
local notation "l" => 2^(width k - maskWidth k)
local notation "C" => Recycle.cost (Nat.choose (m.len k) 2) (count k)
local notation "H" => Recycle.Col (2^(scale k+atRoot k)) (m.len k)
local notation "E" => NativeTriangle.split m k
local notation "DType" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "adv" D:arg => advantage (native k) (dimension k) (publicSamples k) (fresh k) D
local notation "mu" => fresh k

local notation "z" => 2^(tail k)
local notation "y" => 2^(2*(scale k + atRoot k))
local notation "Obs" => Report (2^(maskWidth k)) (2^(2*(scale k + atRoot k))) (m.len k)
local notation "Test" => Report (2^(maskWidth k)) (2^(2*(scale k + atRoot k))) (m.len k) → ProbComp Bool
local notation "reduce" => Restriction.reduce (NativeTriangle.split m k) (native k) (publicSamples k)
local notation "K" => NativeTriangle.correction (NativeTriangle.split m k) (native k) (publicSamples k)
  (width k - (scale k + atRoot k)) (2^(width k - maskWidth k))

theorem output_bits : p = z*y := by
  rw [← pow_add]
  unfold maskWidth
  rw [add_comm _ (tail k)]

theorem bias_bits : 2^b = z*2^r := by rw [← pow_add,add_comm (tail k)]

abbrev Input := Obs

def draw (flag : Bool) : ProbComp (Input m k) := source p y z r d flag

def observer (D : DType) : Test :=
  extend z (NativeTriangle.reader E g pub a D l u v rad retry)

noncomputable def bias (flag : Bool) (F : Test) :=
  |score (draw m k flag) F - score ($ᵗ Input m k) F|

theorem finite (hk : ok) (D : DType) :
    |adv D - bias m k true (observer m k D)| ≤ cost m k + NativeTriangle.baseline k D := by
  let F := reduce D
  have hr : |score (GSWOneCircular.real g N pub mu) D -
      score (draw m k true) (observer m k D)| ≤ NativeTriangle.realCost v u d M rad retry B a := by
    rw [abs_sub_comm]
    unfold score fresh
    rw [← probOutput_congr rfl (Core.block_law E g pub rad retry D)]
    exact real E g pub a (split k) (NativeTriangle.split_large k hk) (large k hk)
      (output_bits k) (power k hk) (bias_bits k) (pow_dvd_pow 2 (Nat.le_add_right _ _))
      rfl rad retry (scales k hk) F
  have hu : |score ($ᵗ Input m k) (observer m k D) - score fair D| ≤ C (Fintype.card H) := by
    rw [observer,RoundTriangle.fair (output_bits k)]
    unfold score
    rw [← probOutput_congr rfl (Core.uniform_law E g pub D)]
    exact NativeTriangle.uniform (split k) (NativeTriangle.split_large k hk) mu K F
  rw [cost,add_assoc]
  exact (SingleScale.compare_five _ (draw m k true >>= observer m k D)
    (($ᵗ Input m k) >>= observer m k D) (fair >>= D) _).trans (add_le_add hr (add_le_add hu le_rfl))

end

/-! ## Polynomial tests on the unequal word widths -/

section

variable {q p u v h l z y n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v]
  [NeZero h] [NeZero l] [NeZero z] [NeZero y]
local notation "N" => Nat.choose d 2
local notation "Suffix" => Fin (Nat.choose d 2) → ZMod z
local notation "Tri" => BatchTranscript (ZMod p) d (Nat.choose d 2)
local notation "Obs" => Report p y d

def wires (p y d w t : ℕ) : Signals (Report p y d) :=
  Set.range (fun i : Fin d × Fin (d.choose 2) × Fin w ↦ fun X : Report p y d ↦
    (word w (X.1 i.1 i.2.1)).getLsbD i.2.2.val) ∪
  Set.range (fun i : Fin (d.choose 2) × Fin t ↦ fun X : Report p y d ↦
    (word t (X.2 i.1)).getLsbD i.2.val)

variable {w j t a : ℕ}

omit [NeZero p] [NeZero y] in
theorem fill_size (hz : p = z*y) (hw : w = j+t) (hj : z = 2^j) (ht : y = 2^t)
    (r : Suffix) : Builds (wires p y d w t) (pull (fill r) (batch p d N w)) 0 := by
  subst w
  have h : BatchSize (wires p y d (j+t) t) (j+t) (fill r) 0 := by
    constructor
    · intro i c
      apply Builds.wires
      rintro _ ⟨l,rfl⟩
      exact Or.inl ⟨(i,c,l),rfl⟩
    intro c
    apply HelperEntropy.join_has hj ht hz (r c) (f := fun X : Obs ↦ X.2 c)
    apply Builds.wires
    rintro _ ⟨l,rfl⟩
    exact Or.inr ⟨(c,l),rfl⟩
  simpa only [mul_zero] using bundle h

omit [NeZero p] [NeZero y] in
theorem extend_size (hz : p = z*y) (hw : w = j+t) (hj : z = 2^j) (ht : y = 2^t)
    {J : Tri → ProbComp Bool} (hs : Mixture (batch p d N w) J a) :
    Mixture (wires p y d w t) (extend z J) a := by
  simpa only [zero_add] using! IntervalCover.Circuit.randomized ($ᵗ Suffix) fill J
    (fun r ↦ fill_size hz hw hj ht r) hs

end

/-! ## Circular security via rounded binary equations on the shorter secret -/

section

variable (m : DimFamily) (k : ℕ)
local notation "ok" => atRoot k ≤ k
local notation "d" => m.len k
local notation "W" => width k
local notation "q" => modulus k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "r" => scale k + atRoot k
local notation "w" => maskWidth k
local notation "e" => tail k
local notation "v" => 2^(scale k + atRoot k)
local notation "p" => 2^(maskWidth k)
local notation "a" => width k - (scale k + atRoot k)
local notation "E" => NativeTriangle.split m k
local notation "DType" => ViewObserver k
local notation "mu" => fresh k
local notation "S" => StoredParity.Circuit.wires k

local notation "y" => 2^(2*(scale k + atRoot k))
local notation "TopW" => 2*(scale k + atRoot k)

def signals : Signals (Input m k) := wires p y d w TopW

theorem efficient (hk : ok) (P : Polynomial ℕ) (D : DType) (hd : Mixture S D (P.eval k)) :
    Mixture (signals m k) (observer m k D) ((NativeTriangle.budget P).eval k) := by
  have hw : w = e + TopW := by unfold maskWidth; omega
  obtain ⟨hr,hs,hu⟩ := fits k hk
  obtain ⟨I,hI,z₀,f,hz,ht,hf,he⟩ := NativeTriangle.randomized E g pub a
    (show q = 2^W by unfold modulus; rfl) (show p = 2^w from rfl)
    (show v = 2^r from rfl) rfl rfl (large k hk) (NativeTriangle.split_large k hk)
    hr (hs.trans hu) mu (NativeTriangle.exterior m k P D hd)
  exact extend_size (output_bits k) hw rfl rfl
    ⟨I,hI,z₀,f,hz,ht,fun i ↦ (hf i).budget (NativeTriangle.gate_bound m k hk P),he⟩

theorem small_difference (hl : Hard dimension) (P₀ : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P₀) :
    negligible (fun i ↦ ENNReal.ofReal
      |advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i) -
        bias m i true (observer m i (D i))|) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (cost_small m)
    (NativeFlip.zero_to_ideal hl P₀ D hd))
  filter_upwards [smaller] with i hi
  exact ENNReal.ofReal_le_ofReal (finite m i hi _)

/-- Only the converted tests are needed for the equivalence. -/
theorem circular_iff (hl : Hard dimension) : Circular ↔
    ∀ (P₀ : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P₀ →
      negligible (fun i ↦ ENNReal.ofReal (bias m i true (observer m i (D i)))) := by
  constructor
  · intro hc P₀ D hd
    refine negligible_of_le ?_ (negligible_ofReal_add (hc P₀ D hd)
      (small_difference m hl P₀ D hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_iff_le_add'.mp
    rw [abs_sub_comm]
    exact le_abs_self _
  intro hc P₀ D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (hc P₀ D hd)
    (small_difference m hl P₀ D hd))
  intro i
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

theorem sufficient (hl : Hard dimension)
    (hs : ∀ (P : Polynomial ℕ) (F : ∀ i, Input m i → ProbComp Bool),
      (∀ᶠ i in atTop, Mixture (signals m i) (F i) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (bias m i true (F i)))) : Circular := by
  apply (circular_iff m hl).mpr
  intro P D hd
  exact hs (NativeTriangle.budget P) (fun i ↦ observer m i (D i))
    (smaller.mono fun i hi ↦ efficient m i hi P _ (hd i))

end

end FormalProof4FHE.LWE.GSWOneCircular.RoundTriangle

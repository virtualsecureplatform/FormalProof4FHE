import FormalProof4FHE.LWE.GSWOneCircularUpperScoreRecognition

/-! # Comparing scores on any inverse polynomial fraction of samples -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UpperScore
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
open NativeTriangle (DimFamily place)
open Recycle (rows encode)
open RoundTriangle (Report maskWidth tail)
open Sketch (accept)
open VectorOnly (useRange)
open RoundCarry (first carry view)

open NativeBias (uniform_average)
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open UpperChoice (Coins draw bottom)
open SparseFlip (real_bound fair_rotation)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)

section

variable (m : DimFamily) (k : ℕ)
local notation "ok" => atRoot k ≤ k
local notation "N" => dimension k
local notation "r" => scale k + atRoot k
local notation "u" => 2^(width k - (scale k + atRoot k))
local notation "a" => width k - (scale k + atRoot k)
local notation "l" => 2^(width k - maskWidth k)
local notation "loss" => Reduction.loss (count k) (wideRadius k) (retries k)
local notation "DType" => ViewObserver k
local notation "adv" D:arg => advantage (native k) (dimension k) (publicSamples k) (fresh k) D

local notation "z" => 2^(tail k)

local notation "Pair" => RoundCarry.Input m k
local notation "keys" => Bits (m.len k)
local notation "eta" => RoundTriangle.cost m k
local notation "upper" => Recycle.Table (Recycle.Vec (2^(scale k + atRoot k)) (m.len k))
  (Nat.choose (m.len k) 2)

local notation "hi" => RoundTriangle.wires (2^(scale k + atRoot k)) (2^(scale k + atRoot k)) (m.len k)
  (scale k+atRoot k) (scale k+atRoot k)

local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k

local notation "amount" D:arg Z:arg s:arg r₀:arg => UpperChoice.error m k (SparseFlip.randomize k D)
  Z s r₀
local notation "goalDiff" D:arg => |MaskLift.target k D|

abbrev Selection := keys → Coins m k → Pair → Pair
noncomputable def probability (Z : Selection m k) :=
  𝔼 s, 𝔼 r₀, success m k (Z s r₀) s r₀

theorem mean : (𝔼 r₀ : Coins m k, charge m k r₀.1 + rho) ≤ eta + rho := by
  rw [NativePad.avg_prod]
  simp only [Finset.expect_const Finset.univ_nonempty]
  exact add_le_add (average_charge m k) le_rfl

theorem average (hk : ok) (Z : Selection m k) (D : DType) :
    probability m k Z * goalDiff D ≤
      (eta + rho) + 𝔼 s, 𝔼 r₀, amount D (Z s r₀) s r₀ := by
  have ht := Finset.expect_le_expect (s := Finset.univ) fun s _ ↦
    Finset.expect_le_expect (s := Finset.univ) fun r₀ _ ↦ match_bound m k hk (Z s r₀) s r₀ D
  simp only [← Finset.expect_mul,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty] at ht
  exact ht.trans (add_le_add (mean m k) le_rfl)

theorem frequent (hk : ok) (Z : Selection m k) (D : DType) (n : ℕ)
    (h : 1 ≤ (n:ℝ) * probability m k Z) :
    adv D ≤ TableSeed.error k D +
      n * ((eta + rho) + 𝔼 s, 𝔼 r₀, amount D (Z s r₀) s r₀) := by
  have hs := mul_le_mul_of_nonneg_right h (abs_nonneg (MaskLift.target k D))
  rw [one_mul,mul_assoc] at hs
  have ht := hs.trans (mul_le_mul_of_nonneg_left (average m k hk Z D) (by positivity))
  exact (sub_le_iff_le_add.mp (abs_le.mp (MaskLift.endpoints k D)).2).trans (add_le_add le_rfl ht)

end

section

variable (u : AnchoredHint.Range)
local notation "f" => useRange u
local notation "keys" i:arg => Bits (DimFamily.len (useRange u) i)
local notation "wire" i:arg => RoundCarry.signals (useRange u) i

local notation "coin" i:arg => Coins (useRange u) i
local notation "change" i:arg => RoundCarry.Input (useRange u) i → RoundCarry.Input (useRange u) i

def Cover (k n j a : ℕ) :=
  ∃ (L : Type) (_ : Fintype L) (_ : Nonempty L), Fintype.card L ≤ j ∧
    ∃ (z : (keys k) → (coin k) → L) (Z : L → change k),
      (∀ l, Builds (wire k) (pull (Z l) (wire k)) a) ∧
      (∀ l, UpperChoice.Keeps f k (Z l)) ∧
      1 ≤ (n:ℝ)*probability f k (fun s r ↦ Z (z s r))

theorem sufficient (hl : Hard u.dim) (N J Q : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, Cover u i (N.eval i) (J.eval i) (Q.eval i)) : Circular := by
  intro P D hd
  obtain ⟨ε,he,hε⟩ := UpperChoice.menu u hl (SparseFlip.budget P) Q J
  have ha := NativeFlip.zero_to_ideal
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension u.upper hl) P D hd
  have hb := negligible_ofReal_add (RoundTriangle.cost_small f) SparseFlip.small_loss
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add ha (scaled N (negligible_ofReal_add hb he)))
  filter_upwards [smaller,h,hε] with i hi hc hv
  obtain ⟨L,hL,hN,hj,z,Z,hz,hp,ht⟩ := hc
  have hw := hv L hj z (fun _ ↦ SparseFlip.randomize i (D i)) Z
    (fun _ ↦ SparseFlip.random_gates i P _ (hd i)) hz hp
  apply ENNReal.ofReal_le_ofReal
  exact (frequent f i hi _ (D i) _ ht).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) (by positivity)))

end

end FormalProof4FHE.LWE.GSWOneCircular.UpperScore

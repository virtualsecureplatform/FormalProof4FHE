import FormalProof4FHE.LWE.GSWOneCircularUpperChoiceSecurity

/-! # The real score is controlled by the lower masks alone -/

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
local notation "d" => m.len k
local notation "T" => Nat.choose (m.len k) 2
local notation "M" => count k
local notation "rad" => wideRadius k
local notation "retry" => retries k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "r" => scale k + atRoot k
local notation "e" => tail k
local notation "v" => 2^(scale k + atRoot k)
local notation "p" => 2^(maskWidth k)
local notation "a" => width k - (scale k + atRoot k)
local notation "loss" => Reduction.loss (count k) (wideRadius k) (retries k)
local notation "step" => NativeResize.movement (m.len k) (Nat.choose (m.len k) 2)
  (2^(width k - (scale k + atRoot k))) (2^(tail k))
local notation "E" => NativeTriangle.split m k
local notation "DType" => ViewObserver k

local notation "z" => 2^(tail k)
local notation "reduce" => Restriction.reduce (NativeTriangle.split m k) (native k) (publicSamples k)

local notation "inner" => 2^(tail k + (scale k + atRoot k))
local notation "keys" => Bits (m.len k)
local notation "suffix" => Fin (Nat.choose (m.len k) 2) → ZMod (2^(tail k))
local notation "eta" => RoundTriangle.cost m k
local notation "lower" => Recycle.Table (Recycle.Vec (2^(tail k + (scale k + atRoot k))) (m.len k))
  (Nat.choose (m.len k) 2)
local notation "upper" => Recycle.Table (Recycle.Vec (2^(scale k + atRoot k)) (m.len k))
  (Nat.choose (m.len k) 2)

local notation "cost" => Recycle.cost (Nat.choose (m.len k) 2) (count k)
  (Fintype.card (Recycle.Col (2^(scale k + atRoot k)) (m.len k)))

local notation "rand" D:arg => SparseFlip.randomize k D
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k
local notation "realAvg" D:arg => BareTriangle.realMean k D
local notation "realAt" D:arg s:arg => score (BareTriangle.output (NativeTriangle.split m k)
  (native k) (publicSamples k) (wideRadius k) (retries k) s true)
  (Restriction.reduce (NativeTriangle.split m k) (native k) (publicSamples k) (SparseFlip.randomize k D))
local notation "fix" => observe k
local notation "penalty" A:arg => TableSeed.realCost (2^(scale k+atRoot k)) (count k) A
local notation "showAt" D:arg Y:arg => accept (RoundCarry.observer m k (SparseFlip.randomize k D) Y)

noncomputable def charge (X : lower) :=
  (loss step + penalty (place p X (fun _ _ ↦ (0 : ZMod v)))) + loss (2^a)

theorem same_digits (X : lower) (D : upper) :
    TableSeed.digits v (place p X D) = TableSeed.digits v (place p X (fun _ _ ↦ (0 : ZMod v))) := by
  have hp : p = v*inner := (RoundCarry.mask_split k).trans (Nat.mul_comm _ _)
  have ht : ((inner : ℕ) : ZMod v) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ⟨z,(pow_add 2 e r).trans (Nat.mul_comm _ _)⟩
  funext i j
  change ((((X i j).val : ZMod p) + ((inner*(D i j).val : ℕ) : ZMod p)).val : ZMod v) =
    ((((X i j).val : ZMod p) + ((inner*(0 : ZMod v).val : ℕ) : ZMod p)).val : ZMod v)
  simp only [← NativeTriangle.low_apply hp,map_add,map_mul,map_natCast,Nat.cast_mul,ht,zero_mul]

theorem same_cost (X : lower) (D : upper) :
    (loss step + penalty (place p X D)) + loss (2^a) = charge m k X := by
  unfold charge TableSeed.realCost
  rw [same_digits]

theorem average_charge : (𝔼 X, charge m k X) ≤ eta := by
  have ht := TableSeed.mask_mean (n := d) («r» := T) (m := M) (RoundTriangle.split k)
  rw [NativeTriangle.split_masks (RoundCarry.mask_split k)] at ht
  simp only [TableSeed.realCost,same_digits,Finset.expect_const Finset.univ_nonempty] at ht
  unfold RoundTriangle.cost NativeTriangle.realCost
  refine le_trans ?_ (le_add_of_nonneg_right (by unfold Recycle.cost; positivity))
  simp only [charge,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add (add_le_add le_rfl ht) le_rfl

theorem centered (s : keys) (D : DType) :
    |realAt D s - realAvg D| ≤ rho := by
  rw [BareTriangle.true_law]
  let f := fun t ↦ fix (rand D) (Restriction.join E Bool (s,t)) (Restriction.join E Bool (s,t))
  have ht := PlantedMasks.uniform_bound (f := f) («g» := fun _ ↦ realAvg D)
    (fun t ↦ real_bound k D (Restriction.join E Bool (s,t)))
  rw [Finset.expect_const Finset.univ_nonempty] at ht
  simp only [f,SparseFlip.genuine,SparseFlip.atNoise] at ht
  exact ht

set_option maxHeartbeats 450000 in
theorem fixed_key (hk : ok) (s : keys) (X : lower) (H₀ : upper) (D : DType) :
    |showAt D (view z s X H₀ true) - realAt D s| ≤ charge m k X := by
  rw [UpperChoice.score_eq,RoundCarry.encodeView,
    ← RoundCarry.packed (RoundCarry.mask_split k) (pow_add 2 e r)
      (RoundCarry.body_split k) rfl,
    ← Finset.expect_const (ι := suffix) Finset.univ_nonempty (realAt D s)]
  refine uniform_average _ _ (fun c ↦ ?_)
  rw [RoundTriangle.fill_report (RoundTriangle.output_bits k) (RoundTriangle.bias_bits k)]
  have hh := TableSeed.point E g pub a (RoundTriangle.split k) (NativeTriangle.split_large k hk)
    (RoundTriangle.large k hk) (RoundTriangle.power k hk) (pow_dvd_pow 2 (Nat.le_add_right _ _))
    rfl rad retry z (RoundTriangle.scales k hk) (reduce (rand D)) (place p X H₀) s _
    (RoundTriangle.bounded c ((binaryEmbed (R := ZMod p) s) ᵥ* rows (place p X H₀))) true
  rw [same_cost] at hh
  exact hh

theorem point (hk : ok) (s : keys) (X : lower) (H₀ : upper) (D : DType) :
    |showAt D (view z s X H₀ true) - realAvg D| ≤ charge m k X + rho :=
  (abs_sub_le _ _ _).trans (add_le_add (fixed_key m k hk s X H₀ D) (centered m k s D))

end

end FormalProof4FHE.LWE.GSWOneCircular.UpperScore

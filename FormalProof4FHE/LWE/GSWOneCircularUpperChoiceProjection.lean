import FormalProof4FHE.LWE.GSWOneCircularCarryActionSecurity

/-! # A statistical bound determined by the lower table alone -/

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
open NativeTriangle (DimFamily down)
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

/-! ## Independence of the uniform error bound from the upper report -/

section

variable {p m v y z d : ℕ} [NeZero p] [NeZero m] [NeZero v] [NeZero y] [NeZero z]
local notation "P" => ZMod p
local notation "V" => ZMod v
local notation "First" => Report m v d
local notation "Second" => BatchTranscript (ZMod v) d (Nat.choose d 2)
local notation "Pair" => Report m v d × BatchTranscript (ZMod v) d (Nat.choose d 2)

local notation "Suffix" => Fin (Nat.choose d 2) → ZMod z

omit [NeZero m] [NeZero z] in
theorem stored (hp : p = v*m) (hm : m = z*v) (hy : y = v*v) (r : Suffix) (X : First)
    (D : Second) :
    down v (fill r (pack p y (X,D))) =
      (of fun i j ↦ (((X.1 i j).val : ℕ) : V),
        fun c ↦ ((r c).val : V) + ((z*(X.2 c).val : ℕ) : V)) := by
  refine Prod.ext ?_ ?_
  · ext i j
    change ((((X.1 i j).val : P) + ((m*(D.1 i j).val : ℕ) : P)).val : V) = _
    rw [← NativeTriangle.low_apply hp,map_add,map_natCast,map_natCast,Nat.cast_mul]
    have ht : (m : V) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ⟨z,hm.trans (Nat.mul_comm _ _)⟩
    simp only [ht,zero_mul,add_zero,of_apply]
  funext c
  let T := pack p y (X,D)
  change ((((r c).val : P) + ((z*(T.2 c).val : ℕ) : P)).val : V) = _
  have he : ((T.2 c).val : V) = X.2 c := by
    rw [← NativeTriangle.low_apply hy]
    exact NativeTriangle.low_join hy (X.2 c) (D.2 c)
  rw [← NativeTriangle.low_apply hp,map_add,map_natCast,map_natCast,Nat.cast_mul,he]
  simp only [Nat.cast_mul,ZMod.natCast_zmod_val]

omit [NeZero m] [NeZero z] in
theorem ignore (hp : p = v*m) (hm : m = z*v) (hy : y = v*v)
    (r : Suffix) (X X' : Pair) (hh : X.1 = X'.1) :
    down v (fill r (pack p y X)) = down v (fill r (pack p y X')) := by
  cases X
  cases X'
  simp only at hh
  rw [stored hp hm hy,stored hp hm hy,hh]

end

/-! ## The price on uniform input remains negligible for arbitrary new upper data -/

section

variable (m : DimFamily) (k : ℕ)
local notation "ok" => atRoot k ≤ k
local notation "d" => m.len k
local notation "M" => count k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "r" => scale k + atRoot k
local notation "e" => tail k
local notation "v" => 2^(scale k + atRoot k)
local notation "p" => 2^(maskWidth k)
local notation "C" => Recycle.cost (Nat.choose (m.len k) 2) (count k)
local notation "H" => Recycle.Col (2^(scale k+atRoot k)) (m.len k)
local notation "E" => NativeTriangle.split m k
local notation "DType" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "mu" => fresh k

local notation "Obs" => Report (2^(maskWidth k)) (2^(2*(scale k + atRoot k))) (m.len k)
local notation "reduce" => Restriction.reduce (NativeTriangle.split m k) (native k) (publicSamples k)
local notation "K" => NativeTriangle.correction (NativeTriangle.split m k) (native k) (publicSamples k)
  (width k - (scale k + atRoot k)) (2^(width k - maskWidth k))

local notation "Pair" => RoundCarry.Input m k
local notation "inner" => 2^(tail k + (scale k + atRoot k))
local notation "suffix" => Fin (Nat.choose (m.len k) 2) → ZMod (2^(tail k))
local notation "packAt" => RoundCarry.encodeView m k
local notation "judge" => RoundCarry.observer m k
local notation "rawReader" D:arg => NativeTriangle.reader («p» := 2^(maskWidth k)) (NativeTriangle.split m k)
  (native k) (publicSamples k) (width k - (scale k + atRoot k)) D (2^(width k - maskWidth k))
  (2^(width k - (scale k + atRoot k))) (2^(scale k + atRoot k)) (wideRadius k) (retries k)
local notation "uniform" D:arg => score (GSWOneCircular.ideal (native k) (dimension k)
  (publicSamples k)) D

def Keeps (Z : Pair → Pair) := ∀ X, (Z X).1 = X.1

noncomputable def price (X : Pair) :=
  𝔼 t : suffix, TableSeed.fairCost v M (fill t (packAt X))

theorem invariant {Z : Pair → Pair} (h : Keeps m k Z) (X : Pair) :
    price m k (Z X) = price m k X := by
  refine Finset.expect_congr rfl fun t _ ↦ ?_
  unfold TableSeed.fairCost
  have hp : p = v*inner := (RoundCarry.mask_split k).trans (Nat.mul_comm _ _)
  rw [RoundCarry.encodeView,ignore hp (pow_add 2 e r) (RoundCarry.body_split k) t (Z X) X (h X)]

theorem score_eq (D : DType) (X : Pair) :
    accept (judge D X) = 𝔼 t : suffix, accept ((rawReader D) (fill t (packAt X))) := by
  simp only [RoundCarry.observer,Function.comp_apply,RoundTriangle.observer,RoundTriangle.extend,
    Sketch.accept,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]

theorem point (hk : ok) (D : DType) (X : Pair) :
    |accept (judge D X) - uniform D| ≤ price m k X := by
  rw [score_eq,← Finset.expect_const (ι := suffix) Finset.univ_nonempty (uniform D),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun t _ ↦ ?_)
  unfold score
  rw [← probOutput_congr rfl (Core.uniform_law E g pub D)]
  exact TableSeed.fair (NativeTriangle.split_large k hk) mu K (reduce D) (fill t (packAt X))

theorem upper_bound :
    (𝔼 X, price m k X) ≤ C (Fintype.card H) := by
  let F := fun Y : Obs ↦ 𝔼 t : suffix, TableSeed.fairCost v M (fill t Y)
  have hh := Fintype.expect_equiv
    (RoundCarry.equiv («d» := d) (RoundCarry.mask_split k) (RoundCarry.body_split k))
    (price m k) F (fun _ ↦ rfl)
  rw [hh]
  exact (RoundTriangle.uniform («d» := d) (RoundTriangle.output_bits k)
    (TableSeed.fairCost v M)).le.trans (TableSeed.table_mean (RoundTriangle.split k))

end

end FormalProof4FHE.LWE.GSWOneCircular.UpperChoice

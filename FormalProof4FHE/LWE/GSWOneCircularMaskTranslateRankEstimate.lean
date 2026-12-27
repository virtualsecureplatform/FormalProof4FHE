import FormalProof4FHE.LWE.GSWOneCircularOrdinaryRankSecurity
import FormalProof4FHE.LWE.GSWOneCircularResponseEnergyOrigin

/-! # Real rank of the test after moving one mask row -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskTranslateRank
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open HelperEntropy (resample resample_square)
open OrdinaryTest (selected bias test)
open ZeroResponse (mask)
open SimultaneousKeys (seeds)
open SameResponse (negate)
open PlantedMasks (delta pulse pulse_mean total_energy)

open OrdinaryRank (response representation)
open ResponseEnergy (rate)
open Extrapolate (score)
open NativePublic (rowMask)

/-! ## Translations of one mask row against a fixed zero-response law -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "flip" => negate (dimension k)

local notation "Obs" => HelperEntropy.Observation k
local notation "Rows" => Fin (dimension k) → HelperEntropy.Image k
local notation "classOf" => SameResponse.tag (ZeroResponse.first k)
local notation "key" => SameResponse.choose (ZeroResponse.first k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "I" => Fin (dimension k)
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "Dtest" => ViewObserver k

/-- One fixed row is translated by the full signal. The response vector is unchanged. -/
noncomputable def rowTest (D : Dtest) (p : I) (s : Ks) (X : Obs) :=
  rate k D (X.1 + rowMask p (-(sig s))) X.2

def law (t : Ks) (C : Rows) : ProbComp (Obs) := do
  let x ← seeds k
  let e ← Noise
  let A := mask k (Matrix.of C) x
  return (A,binaryEmbed t ᵥ* A + e)

noncomputable def table (D : Dtest) (y s : Ks) (C : Rows) :=
  expectation (law k (flip y) C) (rowTest k D (key y) s)

theorem rank_le (D : Dtest) (y : Ks) :
    (Matrix.of (table k D y)).rank ≤ (Matrix.of (rowTest k D (key y))).rank :=
  OrdinaryRank.compose_rank _ _

theorem unit (D : Dtest) (y s : Ks) (C : Rows) : |table k D y s C| ≤ 1 := by
  refine OrdinaryRank.unit _ _ (fun X ↦ ?_)
  rw [rowTest,ResponseEnergy.rate,abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one

theorem same (D : Dtest) (s y : Ks) (h : classOf s = classOf y) :
    response k (test k D) s (flip y) = table k D y s := by
  have hk : key s = key y := congrArg Prod.fst h
  have hs : selected k s = rowMask (key y) (-(sig s)) :=
    (SameResponse.row k s).trans (by rw [hk])
  have ht : binaryEmbed (flip y) ᵥ* selected k s = 0 := SameResponse.inactive k s y h
  funext C
  simp only [table,law,SquaredBias.expectation_bind_nested,expectation_pure,rowTest,ResponseEnergy.rate,
    response,test,score,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind,PartialSearch.event,vecMul_add,ht,add_zero,← hs]

end

/-! ## Reversing the planting comparison inside each class -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "flip" => negate (dimension k)
local notation "K" => (Fintype.card (HelperEntropy.Image k) : ℝ)

local notation "classOf" => SameResponse.tag (ZeroResponse.first k)
local notation "key" => SameResponse.choose (ZeroResponse.first k)
local notation "Dtest" => ViewObserver k

theorem reverse_delta {n : ℕ} {G : Type} [Fintype G] [AddCommGroup G]
    (s t : Bits n) (J : (Fin n → G) → ℝ) :
    delta s t J = delta t s J := by
  rw [← pulse_mean,← pulse_mean]
  exact Finset.expect_congr rfl fun C _ ↦ by simp only [pulse,eq_comm]

noncomputable def priceAt (D : Dtest) (y : Ks) :=
  (OrdinaryRank.changes (flip y) (table k D y)).rank

theorem price_le (D : Dtest) (y : Ks) :
    priceAt k D y ≤ (Matrix.of (rowTest k D (key y))).rank :=
  (OrdinaryRank.changes_rank _ _).trans (rank_le k D y)

noncomputable def diff (D : Dtest) (y s : Ks) := delta (flip y) s (table k D y s)

theorem on_class {α L : Type} [Fintype α] {a : α → L} {f g : α → α → ℝ}
    (h : ∀ y s, a s = a y → f y s = g y s) :
    resample a f = resample a g :=
  le_antisymm (HelperEntropy.resample_le fun y s hs ↦ (h y s hs.symm).le)
    (HelperEntropy.resample_le fun y s hs ↦ (h y s hs.symm).ge)

theorem reverse (D : Dtest) :
    bias k (test k D) = resample classOf (diff k D) := by
  rw [representation,FiberPlant.swap]
  refine on_class fun y s hh ↦ ?_
  simp only [OrdinaryRank.change,diff,same k D s y hh,reverse_delta s (flip y)]

theorem total (D : Dtest) (y : Ks) :
    (∑ s, diff k D y s ^ 2) ≤ priceAt k D y * K :=
  OrdinaryRank.diagonal (OrdinaryRank.changes (flip y) (table k D y))
    (fun s ↦ total_energy (flip y) (table k D y s) (unit k D y s))

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskTranslateRank

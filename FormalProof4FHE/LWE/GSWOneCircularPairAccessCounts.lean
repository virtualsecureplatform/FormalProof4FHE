import FormalProof4FHE.LWE.GSWOneCircularPairAccessWeights

/-! # Explicit allowances for complete rows and scattered pairs -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PairAccess
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open NativeHints (response body upperPart record observeBody)
open NativeFixedBody (uniform)
open NativeSketch (centered total deviation)
open NativeTag (OnMasks Local)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

open FieldBlocks (Design allowance)
open FreshBlockMean (shift move)
open PairCertificates (Admits Reads)
open FieldBlocks (edges)
open PairPacking (Packing)
open SummaryPairs (reaction)

open PackedBlocks (free away chunk Determines Randomized)
open FreshBlockMean (coeff)

open StableChanges (Records fee)

open IntervalCover.Circuit.Gates.Decode (unpack)
open StableKey (Covered Extends)

open BlockChance (block touched)
open PairCertificates (marginal)

section

variable {n : ℕ}
local notation "X" => Fin n
local notation "Pair" => Fin n × Fin n
variable (H : Finset (Fin n))

def Within (V : Finset Pair) (r u : ℕ) :=
  ∃ (T : Finset Pair) (U : Finset X), T.card ≤ r ∧ U.card ≤ u ∧
    ∀ p ∈ V, p ∈ T ∨ p.1 ∈ U ∨ p.2 ∈ U

theorem pairs (V : Finset Pair) {r : ℕ} (h : V.card ≤ r) : Within V r 0 :=
  ⟨V,∅,h,by simp,fun _ hp ↦ Or.inl hp⟩

theorem rows (V : Finset Pair) (U : Finset X) {u : ℕ} (h : U.card ≤ u)
    (he : ∀ p ∈ V, p.1 ∈ U ∨ p.2 ∈ U) : Within V 0 u :=
  ⟨∅,U,by simp,h,fun p hp ↦ Or.inr (he p hp)⟩

theorem pay {V : Finset Pair} {r u m : ℕ} (h : Within V r u) {q : ℝ}
    (hq : u * ((m:ℝ)/n) + r * marginal n m ≤ q) : Affordable n m V q := by
  obtain ⟨T,U,ht,hu,hh⟩ := h
  let w (i : X) : ℝ := if i ∈ U then 1 else 0
  let b (p : Pair) : ℝ := if p ∈ T then 1 else 0
  have hw (i : X) : 0 ≤ w i := by unfold w; split <;> norm_num
  have hb (p : Pair) : 0 ≤ b p := by unfold b; split <;> norm_num
  refine ⟨w,b,⟨hw,fun p _ ↦ hb p,?_⟩,?_⟩
  · intro p hp _
    rcases hh p hp with ht|hi|hj
    · rw [show b p = 1 from ite_eq_left ht]
      exact le_add_of_nonneg_left (add_nonneg (hw _) (hw _))
    · rw [show w p.1 = 1 from ite_eq_left hi]
      linarith [hb p,hw p.2]
    rw [show w p.2 = 1 from ite_eq_left hj]
    linarith [hb p,hw p.1]
  have hm : 0 ≤ marginal n m := by unfold marginal; positivity
  have hw' : (∑ i, w i) ≤ u := by
    simpa [w] using (show (U.card:ℝ) ≤ u by exact_mod_cast hu)
  have hb' : (∑ p ∈ V, b p) ≤ r := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ V)
      (fun i _ _ ↦ hb i)).trans ?_
    simpa [b] using (show (T.card:ℝ) ≤ r by exact_mod_cast ht)
  exact (add_le_add (mul_le_mul_of_nonneg_right hw' (by positivity))
    (mul_le_mul_of_nonneg_right hb' hm)).trans hq

end

theorem length_eq (k : ℕ) : dimension k = 2 * (k+1)^5 :=
  Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq k

def rowCount (k : ℕ) := (k+1)^4 / 27

def pairCount (k : ℕ) := (k+1)^8 / 486

theorem row_price {k : ℕ} (hk : 9 ≤ k) :
    rowCount k * ((twoWidths (atRoot k):ℝ)/dimension k) ≤ 1/3 := by
  rw [← mul_div_assoc,div_le_div_iff₀ (by rw [length_eq]; positivity) (by positivity),one_mul]
  have h := PrecisionGates.at_root k hk
  have hs : 27 * rowCount k ≤ (k+1)^4 := Nat.mul_div_le _ _
  suffices rowCount k * twoWidths (atRoot k) * 3 ≤ dimension k by exact_mod_cast this
  rw [twoWidths,length_eq]
  calc
    _ ≤ rowCount k * (2*(9*(k+1))) * 3 := by gcongr
    _ = 2*(27 * rowCount k)*(k+1) := by ring
    _ ≤ 2*(k+1)^4*(k+1) := by gcongr
    _ = _ := by ring

theorem pair_price {k : ℕ} (hk : 9 ≤ k) :
    pairCount k * marginal (dimension k) (twoWidths (atRoot k)) ≤ 1/3 := by
  rw [PairCertificates.marginal,← mul_div_assoc,
    div_le_div_iff₀ (PairCertificates.positive (BlockChance.large k)) (by positivity),one_mul]
  let m := twoWidths (atRoot k)
  have h : m ≤ 2*(9*(k+1)) := Nat.mul_le_mul_left _ (PrecisionGates.at_root k hk)
  have hs : 486 * pairCount k ≤ (k+1)^8 := Nat.mul_div_le _ _
  have hn : (k+1)^5 ≤ dimension k - 1 := by
    rw [length_eq]
    have : 0 < (k+1)^5 := by positivity
    omega
  suffices pairCount k * (m*(m-1)) * 3 ≤ dimension k * (dimension k-1) by exact_mod_cast this
  calc
    _ ≤ pairCount k * ((2*(9*(k+1)))*(2*(9*(k+1)))) * 3 := by gcongr; omega
    _ = 2*(486*pairCount k)*(k+1)^2 := by ring
    _ ≤ 2*(k+1)^8*(k+1)^2 := by gcongr
    _ = dimension k * (k+1)^5 := by rw [length_eq]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hn

theorem together {k : ℕ} (hk : 9 ≤ k) :
    (rowCount k / 2 : ℕ) * ((twoWidths (atRoot k):ℝ)/dimension k) +
    (pairCount k / 2 : ℕ) * marginal (dimension k) (twoWidths (atRoot k)) ≤ 1/3 := by
  have hw : 2 * (↑(rowCount k / 2):ℝ) ≤ rowCount k := by
    exact_mod_cast Nat.mul_div_le (rowCount k) 2
  have hp : 2 * (↑(pairCount k / 2):ℝ) ≤ pairCount k := by
    exact_mod_cast Nat.mul_div_le (pairCount k) 2
  have hm : 0 ≤ marginal (dimension k) (twoWidths (atRoot k)) := by unfold marginal; positivity
  linarith [(mul_le_mul_of_nonneg_right hw (by positivity :
    0 ≤ (twoWidths (atRoot k):ℝ)/dimension k)).trans (row_price hk),
    (mul_le_mul_of_nonneg_right hp hm).trans (pair_price hk)]

end FormalProof4FHE.LWE.GSWOneCircular.PairAccess

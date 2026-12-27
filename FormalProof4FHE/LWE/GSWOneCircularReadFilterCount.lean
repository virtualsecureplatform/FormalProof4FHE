import FormalProof4FHE.LWE.GSWOneCircularAdaptiveProjectionSecurity

/-! # Counting supports that inspect too many active pairs -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ReadFilter

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

open SparseClique (few supports center encode identity changeGap shift translate)
open HiddenPositions (Choices Enough risk reachNear reachFar)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (order)

open BlockChoice (countAt cells hint support secret Draw)
open MarkedCells (capacity covers picked hit Pairs)
open SparseFlip (indicator)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow gadgetBlock signal_product)
open SparseClique (slope direction cross)

open PairRecord (active trim)
open NativeMarks (keep)

open NativeRecord (Records effect put)

open Tangent.Clique.Direct.Reorder.Block
open Sketch (accept)
open AdaptiveProjection (difference)

section

variable {n r d : ℕ}
local notation "Graph" => Pairs n
local notation "Places" => supports n r

def Sparse (r d : ℕ) (G : Graph) :=
  2*G.card*r.choose 2 ≤ (d+1)*n.choose 2

def missed (r d : ℕ) (G : Graph) :=
  (supports n r).filter fun U ↦ ¬ (active U ∩ G).card ≤ d

theorem total (G : Graph) :
    (∑ U ∈ Places, (active U ∩ G).card) ≤ G.card * (n-2).choose (r-2) := by
  have he (U : Finset (Fin n)) :
      (active U ∩ G).card = ∑ c ∈ G, if c ∈ active U then 1 else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,
      Finset.filter_mem_eq_inter,Finset.inter_comm]
  simp_rw [he]
  rw [Finset.sum_comm,← smul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  simp only [PairRecord.mem]
  exact NativeLibrary.edge_count (d := r) c

theorem half (hr : 2 ≤ r) (G : Graph) (hg : Sparse r d G) :
    2 * (missed r d G).card ≤ (Places).card := by
  have hu : (missed r d G).card * (d+1) ≤ G.card * (n-2).choose (r-2) := by
    refine le_trans ?_ (total G)
    rw [← smul_eq_mul,← Finset.sum_const]
    have hs : missed r d G ⊆ Places := Finset.filter_subset _ _
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hs)
    exact Finset.sum_le_sum fun U hu ↦ Nat.lt_of_not_ge (Finset.mem_filter.mp hu).2
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < d+1)
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hr)
  rw [supports,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,
    mul_right_comm (n.choose r),Nat.choose_mul hr]
  calc
    _ = 2 * ((missed r d G).card * (d+1)) * r.choose 2 := by ring
    _ ≤ 2 * (G.card * (n-2).choose (r-2)) * r.choose 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
    _ = 2 * G.card * r.choose 2 * (n-2).choose (r-2) := by ring
    _ ≤ (d+1) * n.choose 2 * (n-2).choose (r-2) := Nat.mul_le_mul_right _ hg
    _ = _ := by ring

theorem probability (hr : 2 ≤ r) (G : Graph) (hg : Sparse r d G) :
    (𝔼 U ∈ Places, if (active U ∩ G).card ≤ d then 0 else (1:ℝ)) ≤ 1/2 := by
  have hv := half hr G hg
  by_cases hn : (Places).Nonempty
  · have hp : 0 < ((Places).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
    rw [Finset.expect_eq_sum_div_card,div_le_div_iff₀ hp (by norm_num : (0:ℝ) < 2),one_mul]
    have he (U : Finset (Fin n)) : (if (active U ∩ G).card ≤ d then 0 else (1:ℝ)) =
        if ¬ (active U ∩ G).card ≤ d then 1 else 0 := by rw [ite_not]
    simp_rw [he]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,mul_comm]
    exact_mod_cast hv
  rw [Finset.not_nonempty_iff_eq_empty.mp hn]
  simp

end

end FormalProof4FHE.LWE.GSWOneCircular.ReadFilter

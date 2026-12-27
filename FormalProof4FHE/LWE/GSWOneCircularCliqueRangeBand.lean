import FormalProof4FHE.LWE.GSWOneCircularSparseCliqueSecurity

/-! # Security on the full range of even support sizes from 22(k+1) to n/4 -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CliqueRange
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RowColumn (rate change branch compressed)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (sum_expect abs_mean)
open FreshEntropy (Source of_cap advice reserve error)
open NativeHints (Label as_message restore)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank toZero zero_bound)
open PrecisionGates (twoWidths twoWidths_fits)
open NativeShort (dist dif mem_dif)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
open FreshSphere (order bits flip flip_eq spare)
open FreshSphere renaming radius → halfSize
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Products LinearPart product gadgetBlock signal_product at_level at_public)
open SparseClique (supports shift profile leaf changeGap few tokens)

theorem grow (n h : ℕ) (hc : h ≤ n) :
    (SparseClique.few n (h+1)).card * (h+1) ≤ (SparseClique.few n h).card * (n+1) := by
  have hs : supports n h ⊆ SparseClique.few n h := fun _ hu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_powersetCard.mp hu).2.le⟩
  have hu : SparseClique.few n (h+1) ⊆ SparseClique.few n h ∪ supports n (h+1) := by
    intro U ht
    have hh := (Finset.mem_filter.mp ht).2
    by_cases he : U.card ≤ h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by omega⟩)
  have hn := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  rw [SparseClique.size] at hn
  have ht : n.choose h ≤ (SparseClique.few n h).card := by
    rw [← SparseClique.size]
    exact Finset.card_le_card hs
  refine le_trans (Nat.mul_le_mul_right _ hn) ?_
  rw [Nat.add_mul,Nat.choose_succ_right_eq]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _).trans ?_
  rw [← Nat.mul_add,show h+1+(n-h) = n+1 by omega]

theorem step {n h : ℕ} (hn : 8*(h+1) ≤ n) :
    n.choose (2*h) * (n+1) ≤ n.choose (2*(h+1)) * (h+1) := by
  have ha : n.choose (2*h) * 3 ≤ n.choose (2*h+1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (2*h))
    rw [Nat.choose_succ_right_eq,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  rw [show 2*(h+1) = 2*h+1+1 by omega, mul_assoc _ (h+1),show (h+1)*2 = 2*h+1+1 by omega,
    Nat.choose_succ_right_eq]
  refine le_trans ?_ (Nat.mul_le_mul_right _ ha)
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem extend {n m h r : ℕ} (hc : (SparseClique.few n m).card * 2^r ≤ n.choose (2*m))
    (hm : m ≤ h) (hn : 8*h ≤ n) : (SparseClique.few n h).card * 2^r ≤ n.choose (2*h) := by
  induction h,hm using Nat.le_induction with
  | base => exact hc
  | succ h h₀ ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos h)
    rw [mul_right_comm]
    refine (Nat.mul_le_mul_right _ (grow n h (by omega))).trans ?_
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (step hn)

theorem gap (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D,
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        ∀ h, halfSize i ≤ h → 8*h ≤ dimension i →
        ∀ z a, changeGap i h D z a ≤ ε i := by
  obtain ⟨ε,he,h⟩ := SparseClique.bound twoWidths twoWidths_fits hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h,SparseClique.enough] with i hi hh
  intro D hD m hm hn
  have ht : 2*m ≤ dimension i := by omega
  exact hi m D ht (extend hh.2 hm hn) hD

end FormalProof4FHE.LWE.GSWOneCircular.CliqueRange

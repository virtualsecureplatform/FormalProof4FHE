import FormalProof4FHE.LWE.GSWOneCircularNativeMarksSecurity

/-! # Uniform fixed-size subsets from permutations of block layouts -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.UniformMarks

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

open NativeMarks (gap testGap change select)
open MarkMatching (threshold)

section

variable {n r b : ℕ}
local notation "Pts" => Finset (Fin n)
local notation "Perms" => Equiv.Perm (Fin n)

theorem move (U V : Pts) (h : U.card = V.card) :
    ∃ σ : Perms, U.map σ.toEmbedding = V := by
  let e : {x // x ∈ U} ≃ {x // x ∈ V} := Fintype.equivOfCardEq
    (by simpa only [Fintype.card_coe] using h)
  refine ⟨e.extendSubtype,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact e.extendSubtype_mem _ hi
  rw [Finset.card_map,h]

theorem mean_eq (f : Pts → ℝ) (U V : Pts) (h : U.card = V.card) :
    (𝔼 σ : Perms, f (U.map σ.toEmbedding)) = 𝔼 σ : Perms, f (V.map σ.toEmbedding) := by
  obtain ⟨τ,hτ⟩ := move V U h.symm
  refine Fintype.expect_equiv (Equiv.mulRight τ) _ _ fun σ ↦ ?_
  rw [← hτ,Finset.map_map]
  rfl

theorem invariant (f : Pts → ℝ) (r : ℕ) (σ : Perms) :
    (𝔼 U ∈ supports n r, f (U.map σ.toEmbedding)) = 𝔼 V ∈ supports n r, f V := by
  refine Finset.expect_bij (fun U _ ↦ U.map σ.toEmbedding) ?_ (fun _ _ ↦ rfl)
    (fun _ _ _ _ h ↦ Finset.map_injective _ h) ?_
  · intro U hu
    simp only [supports,Finset.mem_powersetCard,Finset.subset_univ,true_and,
      Finset.card_map] at hu ⊢
    exact hu
  intro V hv
  refine ⟨V.map σ.symm.toEmbedding,?_,?_⟩
  · simp only [supports,Finset.mem_powersetCard,Finset.subset_univ,true_and,
      Finset.card_map] at hv ⊢
    exact hv
  ext i
  simp

theorem average (f : Pts → ℝ) (U : Pts) (hr : U.card = r) :
    (𝔼 σ : Perms, f (U.map σ.toEmbedding)) = 𝔼 V ∈ supports n r, f V := by
  have hn : (supports n r).Nonempty := ⟨U,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hr⟩⟩
  calc
    _ = 𝔼 V ∈ supports n r, 𝔼 σ : Perms, f (V.map σ.toEmbedding) := by
      rw [← Finset.expect_const hn (𝔼 σ : Perms, f (U.map σ.toEmbedding))]
      exact Finset.expect_congr rfl fun V hV ↦
        mean_eq f U V (hr.trans (Finset.mem_powersetCard.mp hV).2.symm)
    _ = _ := by
      rw [Finset.expect_comm]
      simp only [invariant,Finset.expect_const Finset.univ_nonempty]

theorem support_map (e : Fin r × Fin b ↪ Fin n) (x : Draw r b) (σ : Perms) :
    support (e.trans σ.toEmbedding) x = (support e x).map σ.toEmbedding := by
  ext i
  simp [BlockChoice.support,Equiv.eq_symm_apply]

theorem symmetrize [NeZero b] (f : Pts → ℝ) (e : Fin r × Fin b ↪ Fin n) :
    (𝔼 V ∈ supports n r, f V) =
      𝔼 σ : Perms, 𝔼 x, f (support (e.trans σ.toEmbedding) x) := by
  rw [Finset.expect_comm (f := fun (σ : Perms) x ↦ f (support (e.trans σ.toEmbedding) x))]
  symm
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Draw r b)) (𝔼 V ∈ supports n r, f V)]
  simp only [support_map]
  exact Finset.expect_congr rfl fun x _ ↦ average f _ (BlockChoice.size e x)

end

end FormalProof4FHE.LWE.GSWOneCircular.UniformMarks

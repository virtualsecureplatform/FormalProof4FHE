import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityAverage
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # Parity hardness at the critical disclosure length -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Parity (walsh bitSign flipBy)
open Fragile (agreesSign vote_wrong)

variable {n : ℕ}

open IntervalCover.Circuit.Gates.Validation (vote_size vote_bound votePoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Disclosure.Selective.Counts
open FormalProof4FHE.BlockBinary
open Filter
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "Mat" => Matrix (Fin (scale k)) (Fin N) R
local notation "U" => Secret k
local notation "draw" => ($ᵗ Mat)

open Disclosure.Selective
open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Digits.Feedback (Plan)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
local notation "CType" => Matrix (Fin N) (Fin (size k)) R
local notation "Q" => (Fintype.card (Fin (size k) → R) : ℝ)
local notation "HType" => Matrix (Fin (size k)) (Fin (count k)) R
local notation "AType" => Matrix (Fin N) (Fin (count k)) R
local notation "Z" => matrixErrorSampler N (count k) (RecursiveQuadraticParameters.narrow k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)

variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

section
variable {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (sets : ∀ i, Finset (Fin (dimension i))) (l : ∀ i, Fin (dimension i))
    (tag : ∀ i, Secret i → I i)
    (hj : ∀ i, l i ∉ sets i) (ha : ∀ i, admissible i (sets i) (l i) (tag i))

include hj ha in
theorem projected_secure (hl : Hard shorter) (p : ℕ) (B : Polynomial ℕ)
    (G : ∀ i, I i → Test i) (hg : ∀ i x, affordable i (G i x) (B.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (projectedRate i (sets i) (l i) (tag i) p (G i))) := by
  obtain ⟨ε,hε,he⟩ := compatible_uniform hl (votePoly p B) sets l hj
  refine negligible_of_eventuallyLE ?_ (root_small (scaled 6 (scaled (Query.poly p) hε)))
  filter_upwards [eventually_ge_atTop 1] with i hi
  apply ENNReal.ofReal_le_ofReal
  simp only [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact (projected_le i _ _ _ _ _ (hj i)).trans
    (exposed_bound i _ _ (hj i) _ (ha i) p (G i)
      (fun x ↦ partial_uniform_bound i _ _ p _ hi B (hg i x) (he i)))

include hj ha in
theorem average_secure (hl : Hard shorter) (B : Polynomial ℕ)
    (G : ∀ i, I i → Test i) (hg : ∀ i x, affordable i (G i x) (B.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (averageBias i (sets i) (l i) (tag i) (G i))) := by
  have hu (i : ℕ) (x : I i) : affordable i (inverted i (G i x)) ((B+1).eval i) := by
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact fun z ↦ combine (hg i x z) (.constant _ false) (fun a _ ↦ !a)
  apply Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Dominance.MarginSample.decay
  intro d
  refine ⟨_,negligible_ofReal_add
    (projected_secure sets l tag hj ha hl (2*(d+1)) B G hg)
    (projected_secure sets l tag hj ha hl (2*(d+1)) (B+1)
      (fun i ↦ inverted i ∘ G i) hu),?_⟩
  filter_upwards [eventually_ge_atTop 2] with i hi
  refine (average_bound i _ _ _ _ d hi).trans (add_le_add le_rfl ?_)
  apply le_mul_of_one_le_left _ (by norm_num)
  unfold Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Dominance.MarginSample.precision
  positivity

include hj ha in
theorem average_uniform (hl : Hard shorter) (B : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (G : I i → Test i), (∀ x, affordable i (G x) (B.eval i)) →
        averageBias i (sets i) (l i) (tag i) G ≤ ε i := by
  have best (i : ℕ) : ∃ G : I i → Test i, (∀ x, affordable i (G x) (B.eval i)) ∧
      ∀ F : I i → Test i, (∀ x, affordable i (F x) (B.eval i)) →
        averageBias i (sets i) (l i) (tag i) F ≤ averageBias i (sets i) (l i) (tag i) G := by
    let S := Finset.univ.filter fun F : I i → Test i ↦ ∀ x, affordable i (F x) (B.eval i)
    have hn : S.Nonempty := ⟨fun _ _ _ ↦ false,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun _ _ ↦ (Builds.constant _ false).budget (Nat.zero_le _)⟩⟩
    obtain ⟨G,hG,hm⟩ := Finset.exists_max_image S (averageBias i (sets i) (l i) (tag i)) hn
    exact ⟨G,(Finset.mem_filter.mp hG).2,fun F hf ↦ hm F (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hf⟩)⟩
  choose G hg hm using best
  exact ⟨_,average_secure sets l tag hj ha hl B G hg,hm⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList

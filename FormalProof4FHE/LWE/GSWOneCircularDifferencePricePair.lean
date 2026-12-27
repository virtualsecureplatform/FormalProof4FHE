import FormalProof4FHE.LWE.GSWOneCircularDifferencePriceBound
import FormalProof4FHE.LWE.GSWOneCircularActiveShiftSecurity

/-! # A block of independent bits conditional on the sum of two secrets -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DifferencePrice
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open NativeResize (movement gate_bound liftTest mixture hashCost hash_bound
  hash_small)
open NativeDouble (noise)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)
local notation "D" => dimension (atRoot k)
local notation "Vector" => Fin (dimension k) → ZMod (modulus k)
local notation "Wires" => HelperEntropy.signals k
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
open NativeBlock (Price Apart Consistent Few row priced shortfall)
open NativeWord (ones penalty penalty_large penalty_le)
open Parity (combine flipBy)

/-- Coordinatewise sum in the ciphertext ring, without reduction to a bit. -/
def total (s r : K) : Vector := binaryEmbed s + binaryEmbed r

theorem fixed (y s t : K) (h : Apart (ones y) s t) :
    total k t (combine t y) = total k s (combine s y) := by
  funext i
  cases hy : y i
  · have he := h i (by simp [ones,hy])
    simp only [total,Pi.add_apply,binaryEmbed,Parity.combine,he]
    rfl
  simp only [total,Pi.add_apply,binaryEmbed,Parity.combine,hy]
  cases ht : t i <;> cases hs : s i <;> simp

theorem block {b : ℕ} {δ : ℝ} (hp : Price k (noise k) D b 1 δ) (hδ : 0 ≤ δ)
    (F : (Vector) → (Check)) (hf : ∀ u, Mixture Wires (F u) b) (y : K) :
    (𝔼 s, NativeBlock.loss k (noise k) (F (total k s (combine s y))) s) ≤
      δ + penalty D y := by
  let U := fun _ : K ↦ ones y
  let G := fun s ↦ F (total k s (combine s y))
  have hu : Consistent U := fun _ _ _ ↦ rfl
  have hm (s : K) : Few k G (U s) s 1 := by
    refine ⟨{row k (G s)},by simp,fun t ht ↦ ?_⟩
    simp only [G,fixed k y s t ht,Finset.mem_singleton]
  refine (priced k (noise k) hp hδ G (fun s ↦ hf _) U hu hm).trans (add_le_add le_rfl ?_)
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
  change shortfall k D (ones y) ≤ _
  unfold shortfall
  split
  · exact penalty_large y (by omega)
  unfold penalty
  positivity

theorem pair {b : ℕ} {δ : ℝ} (hp : Price k (noise k) D b 1 δ) (hδ : 0 ≤ δ)
    (hn : 3*(D+k) ≤ N) (F : (Vector) → (Check)) (hf : ∀ u, Mixture Wires (F u) b) :
    (𝔼 s, 𝔼 r, NativeBlock.loss k (noise k) (F (total k s r)) s) ≤ δ + (1/2:ℝ)^k := by
  have he (s : K) : (𝔼 r, NativeBlock.loss k (noise k) (F (total k s r)) s) =
      𝔼 y, NativeBlock.loss k (noise k) (F (total k s (combine s y))) s := by
    exact (Fintype.expect_equiv (flipBy s) _ _ fun _ ↦ rfl).symm
  simp only [he]
  rw [Finset.expect_comm]
  refine (Finset.expect_le_expect (fun y _ ↦ block k hp hδ F hf y)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (penalty_le hn)

theorem family (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ F : (Fin (dimension i) → ZMod (modulus i)) →
        HelperEntropy.Observation i → ProbComp Bool,
        (∀ u, Mixture (HelperEntropy.signals i) (F u) (P.eval i)) →
        (𝔼 s, 𝔼 r, NativeBlock.loss i (noise i) (F (total i s r)) s) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := pricing hl P 1
  refine ⟨_,negligible_ofReal_add he DiscreteGaussianTail.half_pow_negligible,?_⟩
  have hn : ∀ᶠ i in atTop, 3*(dimension (atRoot i)+i) ≤ dimension i := ActiveShift.enough
  filter_upwards [h,hn] with i hi ht
  have hh := hi.2
  rw [Polynomial.eval_one] at hh
  exact pair i hh hi.1 ht

end

end FormalProof4FHE.LWE.GSWOneCircular.DifferencePrice

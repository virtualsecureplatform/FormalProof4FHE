import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurFiberBalance

/-! # Resampling a subset of the independent pair orientations -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}

open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)

local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)




namespace Blur.Binary.Paired

local notation "ww" => ((width k - cutoff k) + (width k - cutoff k))
local notation "Row" => Fin N → T
local notation "Rows" => ShortRows k D
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

namespace Fiber

variable (p q : Pairing k)

theorem refresh (g : Secret k → ℝ) :
    (𝔼 w, 𝔼 s, g (plug k p w s)) = 𝔼 w, g w := by
  let swap := fun x : Secret k × Secret k ↦ (plug k p x.1 x.2,plug k p x.2 x.1)
  have hs : Function.Involutive swap := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ p.left <;> simp [swap,plug,h]
  have he := Fintype.expect_equiv hs.toPerm (fun x ↦ g (plug k p x.1 x.2))
    (fun x ↦ g x.1) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at he
  simpa only [Finset.expect_const Finset.univ_nonempty] using he

theorem mean (g : Secret k → ℝ) :
    (𝔼 w, 𝔼 s, g (orient k p w s)) = 𝔼 w, g w := by
  refine (refresh k p (fun x ↦ g (shear k p x))).trans ?_
  exact Fintype.expect_equiv (twice k p).toPerm _ _ (fun _ ↦ rfl)

theorem nest (hl : q.left ⊆ p.left) (he : q.next = p.next) (w s t : Secret k) :
    orient k p w (plug k q s t) =
      orient k q (shear k q (orient k p w s)) t := by
  apply (twice k q).injective
  rw [show orient k q _ t = shear k q (plug k q (shear k q (orient k p w s)) t) from rfl,
    twice k q]
  funext i
  by_cases h : i ∈ q.left
  · simp [shear,left_only k q _ h,plug,h,on_left k p w _ i (hl h)]
  by_cases hr : i ∈ q.right
  · have hq := before k q i hr
    rw [he] at hq
    have hp : i ∈ p.right := by simpa using (p.link _).mpr (hl hq)
    have hn := Finset.disjoint_right.mp p.sep hp
    simp [plug,h,shear,hr,he,orient,hp,hn,hq,hl hq,left_only k p _ (hl hq)]
  have hn : p.next.symm i ∉ q.left := by simpa [← he] using
    (show q.next.symm i ∉ q.left from fun H ↦ hr (by simpa using (q.link _).mpr H))
  simp [plug,h,shear,hr,orient,hn]

end Fiber
end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

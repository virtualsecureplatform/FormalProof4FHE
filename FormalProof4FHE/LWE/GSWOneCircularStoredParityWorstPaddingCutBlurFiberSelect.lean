import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurFiberRefresh

/-! # Choosing mixed pairs before sampling their orientations -/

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

variable (p : Pairing k)

def parity (w : Secret k) : Secret k := fun i ↦ !(w (p.next i))

noncomputable def pool (w : Secret k) := aligned k (canonical k p.left) (parity k p w)

theorem tail (hp : 4 * Amplify.dim k ≤ p.left.card) :
    (𝔼 w, flag ((pool k p w).card < Amplify.dim k)) ≤ Real.exp (-(k+1:ℝ)) := by
  have hin : Function.Injective (parity k p) := by
    intro x y he
    funext i
    simpa [parity] using congrFun he (p.next.symm i)
  let σ := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hin)
  refine le_trans ?_ (Binary.rare k (canonical k p.left) hp)
  exact (Fintype.expect_equiv σ (fun w ↦ flag ((pool k p w).card < Amplify.dim k))
    (fun t ↦ flag ((aligned k (canonical k p.left) t).card < Amplify.dim k)) (fun _ ↦ rfl)).le

theorem restrict (w : Secret k) (hw : Amplify.dim k ≤ (pool k p w).card) :
    ∃ q : Pairing k, q.left.card = Amplify.dim k ∧ q.left ⊆ p.left ∧ q.next = p.next ∧
      ∀ s, mixed k q (shear k q (orient k p w s)) := by
  obtain ⟨B,hB,hc⟩ := Finset.exists_subset_card_eq hw
  have hl : B ⊆ p.left := fun _ h ↦ (Finset.mem_filter.mp (hB h)).1
  have hr : B.image p.next ⊆ p.right := by
    intro i hi'
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi'
    exact (p.link _).mpr (hl hj)
  let q : Pairing k := ⟨B,B.image p.next,p.sep.mono hl hr,p.next,
    fun i ↦ by simp⟩
  refine ⟨q,hc,hl,rfl,?_⟩
  intro s i hi'
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi'
  have ht : w (p.next j) = true := by
    simpa [parity] using (Finset.mem_filter.mp (hB hj)).2
  have hx := (p.link j).mpr (hl hj)
  have hn := Finset.disjoint_right.mp p.sep hx
  have he : p.next j ∈ q.right := (q.link j).mpr hj
  simp [shear,he,show q.next = p.next from rfl,orient,hx,hn,plug,ht,hl hj,
    left_only k p _ (hl hj)]

end Fiber
end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

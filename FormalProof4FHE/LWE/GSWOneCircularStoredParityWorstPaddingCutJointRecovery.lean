import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointAverage

/-! # Fixing the sample and direction before seeing the transcript -/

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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

namespace Rectangle

open Blur.Binary.Paired
local notation "Index" => Fin N × Fin N
local notation "Random" => Coin w₀
local notation "Tape" => (Index) → Random
local notation "Offset" => Edge k → Z
local notation "Mask" => Fin N → Z

local notation "Cells" => Finset (Index)
local notation "MatrixZ" => (Index) → Z

namespace Joint

variable {ι β : Type} [AddCommGroup β]
variable (P : Pattern k ι β) (v c : Edge k → ZMod (radixSize k)) (q₀ : ZMod (radixSize k))
variable (w : Fin (dimension k) → ι) (U : β → ZMod (radixSize k))

variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) {l : ℕ}

variable [Fintype ι] [Nonempty ι] [Fintype β] [NeZero l] {γ : Type}
variable (M : γ → β → ZMod (radixSize k))

noncomputable def recovery (d b : ℕ) (r : Fin l → β × Z) :=
  𝔼 y : Sample k u b, 𝔼 A : ShortMasks k D, hit k P v c q₀ w f M r
    (coarseView k d (y.1,A) y.2.1 (integerBox k b y.2.2)) y.2.1

theorem recover (hm : Covers k P q₀ M) (d b : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w, ∃ r : Fin l → β × Z,
      ε * (mean k v c q₀ f d b 0 - mean k v c q₀ f d b P.step -
        recovery k P v c q₀ w f M d b r) ≤ ε^2 + cost k ι l := by
  let H := fun y : Sample k u b ↦ fun A : ShortMasks k D ↦ fun w ↦ fun r : Fin l → β × Z ↦
    hit k P v c q₀ w f M r (coarseView k d (y.1,A) y.2.1 (integerBox k b y.2.2)) y.2.1
  have he := Finset.expect_le Finset.univ_nonempty
    (fun (y : Sample k u b) _ ↦ conditional k P v c q₀ f (l := l) M hm y.2.1 d y.1
      (integerBox k b y.2.2) ε hε)
  rw [← Finset.mul_expect,Finset.expect_sub_distrib,Finset.expect_sub_distrib,
    ← mean_eq,← mean_eq] at he
  let G := fun x : (Fin N → ι) × (Fin l → β × Z) ↦ recovery k P v c q₀ x.1 f M d b x.2
  obtain ⟨⟨w,r⟩,_,hx⟩ := Finset.exists_max_image Finset.univ G Finset.univ_nonempty
  refine ⟨w,r,le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hε.le) he⟩
  change (𝔼 y, 𝔼 A, 𝔼 w, 𝔼 r, H y A w r) ≤ G (w,r)
  have ht (y) (A) : (𝔼 w, 𝔼 r, H y A w r) =
      𝔼 x : (Fin N → ι) × (Fin l → β × Z), H y A x.1 x.2 := by
    rw [← Finset.univ_product_univ,Finset.expect_product]
  simp only [ht]
  conv_lhs => arg 2; ext y; rw [Finset.expect_comm]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty hx

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

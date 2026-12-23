import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointPublic

/-! # One list for all coordinates and all trials -/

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

omit [NeZero u] in
theorem candidate_eq (s : Secret k) (z : β → Z)
    (hz : ∀ a, U a = projection k P w s a + q₀*z a)
    (r : Fin l → β × Z) (d : ℕ) (L : ShortMasks k u) (A : ShortMasks k D × Z) (e : Edge k → ℤ) :
    candidate k P v c q₀ w U f (reroll k z A.2 ∘ r) (coarseView k d (L,A.1) s e) =
      guess k P v s (test k P v c q₀ f d L s e) w A r := by
  have hb (a : Bool) := score_eq k P v c q₀ w U f s z hz 0 a a (by simp) r d L A e
  have hj (i : Fin N) := score_eq k P v c q₀ w U f s z hz (column k P v i).1 false (s i)
    (by
      intro j
      cases hs : s i <;> simp [column,dotProduct_single,binaryEmbed,amount,hs]) r d L A e
  have he : ((0,0) : ShortMasks k D × Z) = 0 := rfl
  simp only [candidate,hb,he,add_zero,hj,guess]
  rfl

variable {γ : Type}

noncomputable def hit (M : γ → β → Z) (r : Fin l → β × Z) (X : PairRows) (s : Secret k) :=
  flag (∃ g, candidate k P v c q₀ w (M g) f r X = s)

variable [Fintype β]

omit [NeZero u] in
theorem covers_guess (M : γ → β → Z) (hm : Covers k P q₀ M)
    (s : Secret k) (d : ℕ) (L : ShortMasks k u) (A : ShortMasks k D × Z) (e : Edge k → ℤ) :
    (𝔼 r : Fin l → β × Z, flag (guess k P v s (test k P v c q₀ f d L s e) w A r = s)) ≤
    𝔼 r : Fin l → β × Z, hit k P v c q₀ w f M r (coarseView k d (L,A.1) s e) s := by
  obtain ⟨g,hg⟩ := hm w s
  choose z hz using hg
  let E : Equiv.Perm (Fin l → β × Z) := Equiv.piCongrRight fun _ ↦ reroll k z A.2
  rw [← Fintype.expect_equiv E (fun r ↦ hit k P v c q₀ w f M (reroll k z A.2 ∘ r)
    (coarseView k d (L,A.1) s e) s) (fun r ↦ hit k P v c q₀ w f M r
    (coarseView k d (L,A.1) s e) s) (fun _ ↦ rfl)]
  apply Finset.expect_le_expect
  intro r _
  unfold hit flag
  split
  next h =>
    split
    · exact le_rfl
    next hn => exact False.elim (hn ⟨g,(candidate_eq k P v c q₀ w (M g) f s z hz r d L A e).trans h⟩)
  split <;> norm_num

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

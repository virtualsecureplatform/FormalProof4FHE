import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPairedParity

/-! # Simultaneous XOR, parity and exterior disclosure -/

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

abbrev Info (n : ℕ) := Secret k × Secret k × Secret k × (Fin n → ZMod 2) × (Fin n → ZMod 2)

def joint (C : Finset (Fin N)) (c : Fin N → Fin n) (s z : Secret k) : Info k n :=
  (flip k s z,maskOff k C s,maskOff k C z,parities k c s,parities k c z)

omit [NeZero u] in
theorem compatible (C : Finset (Fin N)) (c : Fin N → Fin n)
    (G : Info k n → (PairRows) → Bool) :
    Compatible k C c (fun s z ↦ G (joint k C c s z)) := by
  intro p t hz hc s
  have he (x : Secret k) : flip k x (flip k x t) = t := (flip k x).left_inv t
  have ho (i : Fin N) (hi' : i ∉ C) : hint k p s i = s i := by
    have h : i ∉ zone k p := fun h ↦ hi' (hz h)
    simp only [zone,Finset.mem_union,not_or] at h
    simp [hint,maskOff,shear,h.1,h.2]
  have hs : maskOff k C (hint k p s) = maskOff k C s := by
    funext i
    by_cases h : i ∈ C
    · simp [maskOff,h]
    simp [maskOff,h,ho i h]
  have ht : maskOff k C (flip k (hint k p s) t) = maskOff k C (flip k s t) := by
    funext i
    by_cases h : i ∈ C
    · simp [maskOff,h]
    simp [maskOff,h,flip,ho i h]
  simp only [joint,he,hs,ht,secret_hint k p c hc,parity_hint k p c hc]

theorem leak_secure (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (m n : ℕ) (a : Layout i m) (C : Finset (Fin (dimension i)))
        (c : Fin (dimension i) → Fin n)
        (G : Info i n → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        C ⊆ a.U → 12 * Amplify.dim i ≤ C.card → n ≤ Amplify.dim i →
        (∀ v, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {G v} (J.eval i)) →
        |prob i a (fun s z ↦ G (joint i C c s z)) (coarseUnit i) (rootRadius i) -
          ideal i (fun s z ↦ G (joint i C c s z))| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := secure hl J
  exact ⟨ε,hε,h.mono fun i hi' m n a C c G hC ha hn hf ↦
    hi' m n a C c _ hC ha hn (compatible i C c G) (fun _ _ ↦ hf _)⟩

end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

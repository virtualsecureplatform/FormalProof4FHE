import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPairedMatch

/-! # Extending a family of disjoint pairs within color classes -/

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

def same (p : Pairing k) (c : Fin N → Fin n) :=
  ∀ i ∈ p.left, c i = c (p.next i)

theorem duplicate (S : Finset (Fin N)) (c : Fin N → Fin n) (h : n < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ c x = c y := by
  by_contra! hh
  apply h.not_ge
  rw [← Fintype.card_fin n,← Finset.card_univ]
  apply Finset.card_le_card_of_injOn c (fun x _ ↦ Finset.mem_univ _)
  exact fun x hx y hy he ↦ by_contra fun hxy ↦ hh x hx y hy hxy he

theorem grow (p : Pairing k) (c : Fin N → Fin n) (hc : same k p c)
    (x y : Fin N) (hx : x ∉ zone k p) (hy : y ∉ zone k p) (hne : x ≠ y) (he : c x = c y) :
    ∃ q : Pairing k, q.left = insert x p.left ∧ q.right = insert y p.right ∧ same k q c := by
  simp only [zone,Finset.mem_union,not_or] at hx hy
  let σ := p.next.trans (Equiv.swap (p.next x) y)
  have old (i : Fin N) (hi' : i ∈ p.left) : σ i = p.next i := by
    have h1 : p.next i ≠ p.next x := fun e ↦ hx.1 (p.next.injective e ▸ hi')
    have h2 : p.next i ≠ y := fun e ↦ hy.2 (e ▸ (p.link i).mpr hi')
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have fresh : σ x = y := by simp [σ]
  have hd : Disjoint (insert x p.left) (insert y p.right) := by
    have hs := Finset.disjoint_left.mp p.sep
    apply Finset.disjoint_left.mpr
    simp only [Finset.mem_insert]
    grind
  have link (i : Fin N) : σ i ∈ insert y p.right ↔ i ∈ insert x p.left := by
    simp only [Finset.mem_insert]
    constructor
    · rintro (h|h)
      · exact Or.inl (σ.injective (h.trans fresh.symm))
      have ht := before k p _ h
      have hv := old _ ht
      rw [Equiv.apply_symm_apply] at hv
      exact Or.inr (σ.injective hv ▸ ht)
    rintro (rfl|h)
    · exact Or.inl fresh
    exact Or.inr (by rw [old _ h]; exact (p.link _).mpr h)
  refine ⟨⟨_,_,hd,σ,link⟩,rfl,rfl,?_⟩
  intro i hi'
  change c i = c (σ i)
  rcases Finset.mem_insert.mp hi' with rfl|hi'
  · rwa [fresh]
  rw [old _ hi']
  exact hc i hi'

end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

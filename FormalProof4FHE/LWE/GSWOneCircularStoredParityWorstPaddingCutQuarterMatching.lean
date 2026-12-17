import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutQuarterObstruction

/-! # Disjoint sensitive rows within every large block -/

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




namespace Quarter

local notation "Rows" => ShortRows k D
local notation "Tape" => Edge k → Bool × Bool
local notation "Pattern" => Edge k → Bool
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

def ends (j : Edge k) : Vertices := {j.val.1,j.val.2}

def support (B : Edges) : Vertices :=
  B.image (fun j ↦ j.val.1) ∪ B.image (fun j ↦ j.val.2)

theorem matching (K : Edges) (a : ℕ) (hm : ((a:ℝ)+1) * mass k K < 1)
    (r : ℕ) (hr : 2^(2*r) ≤ a+1) :
    ∃ B : Edges, B ⊆ K ∧ B.card = r ∧
      (B : Set (Edge k)).Pairwise (fun x y ↦ Disjoint (ends k x) (ends k y)) := by
  induction r with
  | zero => exact ⟨∅,Finset.empty_subset _,rfl,by simp⟩
  | succ r ih =>
    have ht : 2^(2*r) ≤ a+1 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*r ≤ 2*(r+1))).trans hr
    obtain ⟨B,hB,he,hp⟩ := ih ht
    have hc : (support k B).card ≤ 2*r := by
      unfold support
      rw [two_mul,← he]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have hn : ¬ covers k (support k B) K := fun h ↦
      (cover_size k K a hm _ h).not_ge ((Nat.pow_le_pow_right (by decide) hc).trans ht)
    unfold covers at hn
    push Not at hn
    obtain ⟨j,hj,h₁,h₂⟩ := hn
    have hs (x : Edge k) (hx : x ∈ B) : ends k x ⊆ support k B := by
      simp only [ends,Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩
    have hd (x : Edge k) (hx : x ∈ B) : Disjoint (ends k j) (ends k x) := by
      apply Finset.disjoint_left.mpr
      intro i hi' hix
      have hz := hs x hx hix
      simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hi'
      rcases hi' with rfl|rfl
      · exact h₁ hz
      exact h₂ hz
    have hnew : j ∉ B := fun h ↦ h₁ (hs j h (by simp [ends]))
    refine ⟨insert j B,Finset.insert_subset hj hB,by rw [Finset.card_insert_of_notMem hnew,he],?_⟩
    intro x hx' y hy' hne
    rcases Finset.mem_insert.mp hx' with rfl|hx <;> rcases Finset.mem_insert.mp hy' with rfl|hy
    · exact (hne rfl).elim
    · exact hd y hy
    · exact (hd x hx).symm
    exact hp hx hy hne

end Quarter

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

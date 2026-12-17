import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPenaltyCritical

/-! # Disjoint critical edges in every large set outside the parity support -/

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


local notation "Table" => ShortRows k D
local notation "Edges" => Finset (Edge k)

def separateEdges (l r : Edge k) :=
  l.val.1 ≠ r.val.1 ∧ l.val.1 ≠ r.val.2 ∧ l.val.2 ≠ r.val.1 ∧ l.val.2 ≠ r.val.2

theorem covered_matching (L : Edges) (v : Secret k) (hc : coversParity k L v)
    (m : ℕ) (U : Finset (Fin N)) (hv : outerProbe k U v)
    (hu : hiddenSize k + 2*m ≤ U.card) :
    ∃ B ⊆ L, B.card = m + 1 ∧ (∀ l ∈ B, insidePair k U l) ∧
      ∀ l ∈ B, ∀ r ∈ B, l ≠ r → separateEdges k l r := by
  have chooseEdge (V : Finset (Fin N)) (hV : outerProbe k V v) (hh : hiddenSize k ≤ V.card) :
      ∃ l ∈ L, insidePair k V l := by
    obtain ⟨W,hw,he⟩ := Finset.exists_subset_card_eq hh
    obtain ⟨l,hl,ha,hb⟩ := hc W he ⟨hV.1,fun a h ↦ hV.2 a (hw h)⟩
    exact ⟨l,hl,hw ha,hw hb⟩
  induction m generalizing U with
  | zero =>
    obtain ⟨l,hl,hi⟩ := chooseEdge U hv (by omega)
    exact ⟨{l},Finset.singleton_subset_iff.mpr hl,by simp,by simpa using hi,by simp⟩
  | succ m ih =>
    obtain ⟨l,hl,ha,hb⟩ := chooseEdge U hv (by omega)
    let V := (U.erase l.val.1).erase l.val.2
    have hs : V ⊆ U := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have he : l.val.2 ∈ U.erase l.val.1 :=
      Finset.mem_erase.mpr ⟨(ne_of_lt l.property).symm,hb⟩
    have hd : hiddenSize k + 2*m ≤ V.card := by
      unfold V
      rw [Finset.card_erase_of_mem he,Finset.card_erase_of_mem ha]
      omega
    obtain ⟨B,hB,hcard,hIn,hSep⟩ := ih V ⟨hv.1,fun a h ↦ hv.2 a (hs h)⟩ hd
    have avoid (r) (hr : r ∈ B) : separateEdges k l r := by
      obtain ⟨h1,h2⟩ := hIn r hr
      simp only [V,Finset.mem_erase] at h1 h2
      exact ⟨h1.2.1.symm,h2.2.1.symm,h1.1.symm,h2.1.symm⟩
    have hn : l ∉ B := fun h ↦ (avoid l h).1 rfl
    refine ⟨insert l B,Finset.insert_subset hl hB,by rw [Finset.card_insert_of_notMem hn,hcard],?_,?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact ⟨ha,hb⟩
      exact ⟨hs (hIn r hr).1,hs (hIn r hr).2⟩
    intro r hr t ht hne
    rcases Finset.mem_insert.mp hr with rfl | hrB <;>
      rcases Finset.mem_insert.mp ht with rfl | ht
    · exact (hne rfl).elim
    · exact avoid t ht
    · have h := avoid r hrB
      exact ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩
    exact hSep r hrB t ht hne

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

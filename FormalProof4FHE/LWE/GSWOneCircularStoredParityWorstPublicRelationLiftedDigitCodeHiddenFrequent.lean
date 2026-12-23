import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenBlock

/-! # Discarding heavy output values in each class of correct secrets -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

open Correction.Affine.Digits.Feedback (Plan delta)
open FormalProof4FHE.BlockBinary

open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto TFHE.NoiseBounds
local notation "V" => Fin N → R
local notation "U" => Fin (size k - 1)
local notation "A0" => Matrix U (Fin N) R
local notation "Challenge" => A0 × (Fin N → R)
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "smallErr" => ProbComp.sampleIID N chi
local notation "smallLWE" => binary (size k - 1) N chi
local notation "blanks" => ($ᵗ (Fin N → R))

local notation "Rtail" => (U → R)
local notation "Qt" => (Fintype.card Rtail : ℝ)
variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

variable (A B : Finset (Fin (dimension k)))

def knownClass (S : Finset (Secret k)) (a : ↥A → Bool) :=
  S.filter fun t ↦ readOnly k A t = a

def valueClass (S : Finset (Secret k)) (a : ↥A → Bool) (b : ↥B → Bool) :=
  (knownClass k A S a).filter fun t ↦ readOnly k B t = b

def frequentValues (S : Finset (Secret k)) (a : ↥A → Bool) (r : ℕ) :=
  Finset.univ.filter fun b : ↥B → Bool ↦
    0 < (knownClass k A S a).card ∧
      (knownClass k A S a).card ≤ 2^r * (valueClass k A B S a b).card

theorem value_sum (S : Finset (Secret k)) (a : ↥A → Bool) :
    (∑ b, (valueClass k A B S a b).card) = (knownClass k A S a).card := by
  simp only [valueClass,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem frequent_card (S : Finset (Secret k)) (a : ↥A → Bool) (r : ℕ) :
    (frequentValues k A B S a r).card ≤ 2^r := by
  let F := frequentValues k A B S a r
  by_cases h : F.Nonempty
  · obtain ⟨b,hb⟩ := h
    have hp := (Finset.mem_filter.mp hb).2.1
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = ∑ _b ∈ F, (knownClass k A S a).card := by simp [F]
      _ ≤ ∑ b ∈ F, 2^r * (valueClass k A B S a b).card :=
        Finset.sum_le_sum fun _ hm ↦ (Finset.mem_filter.mp hm).2.2
      _ ≤ ∑ b, 2^r * (valueClass k A B S a b).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := by rw [← Finset.mul_sum,value_sum]
  exact (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)).le.trans
    (Nat.zero_le _)

def rareValue (S : Finset (Secret k)) (r : ℕ) (t : Secret k) :=
  2^r * (valueClass k A B S (readOnly k A t) (readOnly k B t)).card <
    (knownClass k A S (readOnly k A t)).card

noncomputable def rareSolutions (S : Finset (Secret k)) (r : ℕ) :=
  S.filter (rareValue k A B S r)

theorem nonrare_mem (S : Finset (Secret k)) (r : ℕ) (t : Secret k)
    (ht : t ∈ S \ rareSolutions k A B S r) :
    readOnly k B t ∈ frequentValues k A B S (readOnly k A t) r := by
  obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp ht
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.card_pos.mpr
    ⟨t,Finset.mem_filter.mpr ⟨hs,rfl⟩⟩,?_⟩
  exact le_of_not_gt fun h ↦ hn (Finset.mem_filter.mpr ⟨hs,h⟩)

theorem rare_bound (hj : j ∉ T) (r : ℕ)
    (ha : A.card + r + k ≤ scale k ^ 5)
    (ht : A.card + r + T.card + depth k + k ≤ N)
    (hb : A.card + r + k ≤ (A ∪ B).card)
    (S : CType → Finset (Secret k)) (hs : ∀ C, S C ⊆ side k j true)
    (hz : ∀ C t, t ∈ S C → imageOf k C t = 0) :
    (hiddenMean k T fun C ↦ ((S C).card:ℝ) / Q) ≤
      (hiddenMean k T fun C ↦ ((rareSolutions k A B (S C) r).card:ℝ) / Q) + tagLoss k := by
  let U' := fun C ↦ S C \ rareSolutions k A B (S C) r
  have h := block_list_bound k T j A B hj r ha ht hb U'
    (fun C t hu ↦ hs C (Finset.mem_sdiff.mp hu).1)
    (fun C t hu ↦ hz C t (Finset.mem_sdiff.mp hu).1)
    (fun C a ↦ frequentValues k A B (S C) a r)
    (fun C a ↦ frequent_card k A B (S C) a r)
    (fun C ↦ nonrare_mem k A B (S C) r)
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [← hidden_add]
  apply hidden_mono
  intro C
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh : rareSolutions k A B (S C) r ⊆ S C := Finset.filter_subset _ _
  have hu : (S C).card ≤ (rareSolutions k A B (S C) r).card + (U' C).card := by
    unfold U'
    rw [Finset.card_sdiff_of_subset hh]
    omega
  exact_mod_cast hu

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

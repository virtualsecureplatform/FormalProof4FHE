import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenTagBound

/-! # Counting guesses for an output block after reading a separate block -/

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

def blockTag (t : Secret k) := (readOnly k A t,readOnly k B t)

theorem block_fiber (t : Secret k) :
    ((side k j true).filter fun u ↦ blockTag k A B t = blockTag k A B u).card ≤
      2^(N - (A ∪ B).card) := by
  have h := agreements_card k (A ∪ B)ᶜ t (side k j true)
  rw [Finset.card_compl,Fintype.card_fin] at h
  refine le_trans (Finset.card_le_card ?_) h
  intro u hu
  obtain ⟨hs,he⟩ := Finset.mem_filter.mp hu
  refine Finset.mem_filter.mpr ⟨hs,?_⟩
  intro i hi
  have hm := Finset.mem_union.mp (Finset.notMem_compl.mp hi)
  rcases hm with ha|hb
  · exact congrFun (congrArg Prod.fst he) ⟨i,ha⟩
  exact congrFun (congrArg Prod.snd he) ⟨i,hb⟩

theorem block_label_card (S : Finset (Secret k)) (r : ℕ)
    (menu : (↥A → Bool) → Finset (↥B → Bool)) (hm : ∀ a, (menu a).card ≤ 2^r)
    (hs : ∀ t ∈ S, readOnly k B t ∈ menu (readOnly k A t)) :
    (S.image (blockTag k A B)).card ≤ 2^(A.card+r) := by
  let Ls := fun a ↦ (menu a).image (fun b ↦ (a,b))
  have h : S.image (blockTag k A B) ⊆ Finset.univ.biUnion Ls := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨readOnly k A t,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨_,hs t ht,rfl⟩⟩
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (g := fun _ ↦ 2^r)
    (fun a _ ↦ Finset.card_image_le.trans (hm a))).trans ?_
  simp [pow_add]

theorem block_list_bound (hj : j ∉ T) (r : ℕ)
    (ha : A.card + r + k ≤ scale k ^ 5)
    (ht : A.card + r + T.card + depth k + k ≤ N)
    (hb : A.card + r + k ≤ (A ∪ B).card)
    (S : CType → Finset (Secret k)) (hs : ∀ C, S C ⊆ side k j true)
    (hz : ∀ C t, t ∈ S C → imageOf k C t = 0)
    (menu : CType → (↥A → Bool) → Finset (↥B → Bool))
    (hm : ∀ C a, (menu C a).card ≤ 2^r)
    (hc : ∀ C t, t ∈ S C → readOnly k B t ∈ menu C (readOnly k A t)) :
    (hiddenMean k T fun C ↦ ((S C).card:ℝ) / Q) ≤ tagLoss k := by
  have hu : (A ∪ B).card ≤ N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have h := tagged_bound k T j (blockTag k A B) hj _ (A.card+r) (block_fiber k j A B)
    S hs hz (fun C ↦ block_label_card k A B (S C) r (menu C) (hm C) (hc C))
  exact (le_abs_self _).trans (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (h.trans (tag_cost k T _ _ ha ht (by omega))))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

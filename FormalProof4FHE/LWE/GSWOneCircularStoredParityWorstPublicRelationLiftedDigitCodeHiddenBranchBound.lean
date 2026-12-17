import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenBranch

/-! # The simultaneous restrictions discard negligible kernel mass -/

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

variable {I : Type} [Fintype I] (A B : I → Finset (Fin (dimension k))) (r : ℕ)

theorem core_balance (hj : j ∉ T)
    (ha : ∀ i, (A i).card + r + k ≤ scale k ^ 5)
    (ht : ∀ i, (A i).card + r + T.card + depth k + k ≤ N)
    (hb : ∀ i, (A i).card + r + k ≤ (A i ∪ B i).card)
    (S : CType → Finset (Secret k)) (hs : ∀ C, S C ⊆ side k j true)
    (hz : ∀ C t, t ∈ S C → imageOf k C t = 0) :
    (hiddenMean k T fun C ↦ ((S C).card:ℝ) / Q) ≤
      (hiddenMean k T fun C ↦ ((branchCore k A B r (S C)).card:ℝ) / Q) +
      Fintype.card I * tagLoss k := by
  choose cuts hc hv hu using fun C ↦ prune_classes k A B r (S C)
  have h (i : I) : (hiddenMean k T fun C ↦ ((cuts C i).card:ℝ) / Q) ≤ tagLoss k := by
    refine block_list_bound k T j (A i) (B i) hj r (ha i) (ht i) (hb i) _
      (fun C ↦ (hc C i).trans (hs C)) (fun C t h ↦ hz C t (hc C i h))
      (fun C a ↦ (knownClass k (A i) (cuts C i) a).image (readOnly k (B i)))
      (fun C ↦ hv C i) ?_
    intro C t h
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  have hm : (∑ i, hiddenMean k T fun C ↦ ((cuts C i).card:ℝ) / Q) ≤
      Fintype.card I * tagLoss k := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)
  refine le_trans ?_ (add_le_add le_rfl hm)
  rw [← hidden_sum k T Finset.univ (fun i C ↦ ((cuts C i).card:ℝ)/Q),← hidden_add]
  apply hidden_mono
  intro C
  have hh : S C ⊆ branchCore k A B r (S C) ∪ Finset.univ.biUnion (cuts C) := by
    intro t ht
    rcases hu C t ht with h'|⟨i,hi⟩
    · exact Finset.mem_union_left _ h'
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have he := (Finset.card_le_card hh).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))
  rw [← Finset.sum_div,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity)

noncomputable def coreMass (p : Plan k) (g : MatrixReader k)
    (C : CType) (H : HType) (E : AType) (e : Body k) :=
  ((branchCore k A B r (solvedVectors k p j g C H E e)).card:ℝ) / Q

noncomputable def coreLoad (p : Plan k) (g : MatrixReader k) :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
    hiddenMean k T fun C ↦ coreMass k j A B r p g C H E e

theorem core_bound (hj : j ∉ T)
    (ha : ∀ i, (A i).card + r + k ≤ scale k ^ 5)
    (ht : ∀ i, (A i).card + r + T.card + depth k + k ≤ N)
    (hb : ∀ i, (A i).card + r + k ≤ (A i ∪ B i).card)
    (p : Plan k) (g : MatrixReader k) :
    hiddenLoad k T j p g ≤ coreLoad k T j A B r p g + Fintype.card I * tagLoss k := by
  rw [hidden_noise_first,coreLoad]
  have he (H : HType) (E : AType) (e : Body k) :
      hiddenMean k T (fun C ↦ solvedMass k p j g C H E e) ≤
        hiddenMean k T (fun C ↦ coreMass k j A B r p g C H E e) +
          Fintype.card I * tagLoss k :=
    core_balance k T j A B r hj ha ht hb (fun C ↦ solvedVectors k p j g C H E e)
      (fun _ ↦ Finset.filter_subset _ _) (fun _ _ h ↦ (Finset.mem_filter.mp h).2.1)
  refine (Span.mono_E _ fun H ↦ Span.mono_E _ fun E ↦ Span.mono_E _ fun e ↦ he H E e).trans_eq ?_
  simp only [expectation_add,expectation_const]

omit [Fintype I] in
theorem core_le (p : Plan k) (g : MatrixReader k) :
    coreLoad k T j A B r p g ≤ hiddenLoad k T j p g := by
  rw [hidden_noise_first]
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  apply hidden_mono
  intro C
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Finset.card_le_card (core_subset k A B r _))) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

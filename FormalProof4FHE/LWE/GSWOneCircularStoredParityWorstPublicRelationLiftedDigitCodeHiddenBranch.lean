import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenFrequent

/-! # Simultaneous branching of correct answers under several restrictions -/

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

variable {I : Type} (A B : I → Finset (Fin (dimension k))) (r : ℕ)

def branches (S : Finset (Secret k)) :=
  ∀ t ∈ S, ∀ i, 2^r <
    ((knownClass k (A i) S (readOnly k (A i) t)).image (readOnly k (B i))).card

noncomputable def branchCore (S : Finset (Secret k)) :=
  S.filter fun t ↦ ∃ U' ⊆ S, t ∈ U' ∧ branches k A B r U'

theorem core_subset (S : Finset (Secret k)) : branchCore k A B r S ⊆ S :=
  Finset.filter_subset _ _

theorem core_contains {S U' : Finset (Secret k)} (hs : U' ⊆ S) (hu : branches k A B r U') :
    U' ⊆ branchCore k A B r S :=
  fun _ ht ↦ Finset.mem_filter.mpr ⟨hs ht,U',hs,ht,hu⟩

theorem core_branches (S : Finset (Secret k)) : branches k A B r (branchCore k A B r S) := by
  intro t ht i
  obtain ⟨U',hs,ht',hu⟩ := (Finset.mem_filter.mp ht).2
  refine (hu t ht' i).trans_le (Finset.card_le_card (Finset.image_mono _ ?_))
  exact Finset.filter_subset_filter _ (core_contains k A B r hs hu)

theorem prune_classes (S : Finset (Secret k)) :
    ∃ cuts : I → Finset (Secret k),
      (∀ i, cuts i ⊆ S) ∧
      (∀ i a, ((knownClass k (A i) (cuts i) a).image (readOnly k (B i))).card ≤ 2^r) ∧
      ∀ t ∈ S, t ∈ branchCore k A B r S ∨ ∃ i, t ∈ cuts i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : branches k A B r S
    · refine ⟨fun _ ↦ ∅,fun _ ↦ Finset.empty_subset _,?_,fun t ht ↦
        Or.inl (core_contains k A B r (Finset.Subset.refl S) hs ht)⟩
      simp [knownClass]
    unfold branches at hs
    push Not at hs
    obtain ⟨v,hv,i,hi⟩ := hs
    let a := readOnly k (A i) v
    let D' := knownClass k (A i) S a
    have hd : D' ⊆ S := Finset.filter_subset _ _
    have hv' : v ∈ D' := Finset.mem_filter.mpr ⟨hv,rfl⟩
    have hlt : S \ D' ⊂ S :=
      ⟨Finset.sdiff_subset,fun h ↦ (Finset.mem_sdiff.mp (h hv)).2 hv'⟩
    obtain ⟨cuts,hc,hb,hr⟩ := ih (S \ D') hlt
    refine ⟨fun l ↦ if l = i then D' ∪ cuts l else cuts l,?_,?_,?_⟩
    · intro l
      dsimp only
      have h := (hc l).trans (Finset.sdiff_subset : S \ D' ⊆ S)
      split
      · exact Finset.union_subset hd h
      exact h
    · intro l b
      dsimp only
      by_cases hl : l = i
      · subst l
        rw [ite_eq_left rfl]
        by_cases hba : b = a
        · subst b
          refine le_trans (Finset.card_le_card (Finset.image_mono _ ?_)) hi
          intro t ht
          obtain ⟨hu,he⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_union.mp hu |>.elim
            (fun h ↦ hd h) (fun h ↦ (Finset.mem_sdiff.mp (hc i h)).1),he⟩
        refine le_trans (Finset.card_le_card (Finset.image_mono _ ?_)) (hb i b)
        intro t ht
        obtain ⟨hu,he⟩ := Finset.mem_filter.mp ht
        refine Finset.mem_filter.mpr ⟨(Finset.mem_union.mp hu).resolve_left ?_,he⟩
        intro h
        exact hba (he.symm.trans (Finset.mem_filter.mp h).2)
      rw [ite_eq_right hl]
      exact hb l b
    intro t ht
    by_cases hd' : t ∈ D'
    · exact Or.inr ⟨i,by dsimp only; rw [ite_eq_left rfl]; exact Finset.mem_union_left _ hd'⟩
    rcases hr t (Finset.mem_sdiff.mpr ⟨ht,hd'⟩) with h | ⟨l,hl⟩
    · exact Or.inl (core_contains k A B r
        ((core_subset k A B r _).trans Finset.sdiff_subset) (core_branches k A B r _) h)
    refine Or.inr ⟨l,?_⟩
    dsimp only
    split
    · exact Finset.mem_union_right _ hl
    exact hl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

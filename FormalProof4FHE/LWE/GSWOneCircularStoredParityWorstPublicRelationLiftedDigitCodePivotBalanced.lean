import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotCover

/-! # Completeness of half-length labels for independent-matrix upper bounds -/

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

private theorem size_bound {I : Type} [Fintype I] (e : Secret k ≃ I × I) (t : Secret k) :
    classSize k (fun u ↦ (e u).1) t ≤ Fintype.card I := by
  unfold classSize
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun u ↦ (e u).2)
  · exact fun _ _ ↦ Finset.mem_univ _
  intro x hx y hy h
  exact e.injective (Prod.ext ((Finset.mem_filter.mp hx).2.trans
    (Finset.mem_filter.mp hy).2.symm) h)

private theorem same_class {I : Type} (a : Secret k → I) (t u : Secret k) (h : a t = a u) :
    resample k a t = resample k a u := by
  funext w
  simp only [resample,h]

theorem balanced_label : ∃ a : Secret k → (Y), ∀ t, classSize k a t ≤ Fintype.card (Y) := by
  have hc : Fintype.card (Secret k) = Fintype.card ((Fin D → R) × (Fin D → R)) := by
    rw [Fintype.card_prod,← sq]
    exact_mod_cast size_identity k
  let e := Fintype.equivOfCardEq hc
  exact ⟨fun t ↦ (e t).1,size_bound k e⟩

theorem exists_cover (f : Guess k) (i : Fin D) :
    ∃ A, Cover k f i A ∧ singleMean k A ≤ naturalRate k f (pivot i) := by
  obtain ⟨a,ha⟩ := balanced_label k
  let J : Panel k := fun C t ↦ if imageOf k C t = pivot i then responseAt k f (pivot i) C t else 0
  let K := resample k a
  let A : Panel k := fun C t ↦ min 1 (Q * mix k K J C t)
  have hd : Diffuse k K 1 := resample_diffuse k a 1 (by rw [one_mul]; exact Finset.card_le_univ _)
  have hn (C t) : 0 ≤ J C t := by
    unfold J
    split
    · exact (response_range k f _ C t).1
    exact le_rfl
  have hp (C t u) : 0 ≤ K t u * J C u := mul_nonneg (hd.nonneg t u) (hn C u)
  refine ⟨A,⟨?_,?_,a,?_⟩,?_⟩
  · intro C t
    exact ⟨le_min zero_le_one (mul_nonneg (by positivity) (Finset.sum_nonneg
      (fun u _ ↦ hp C t u))), min_le_left _ _⟩
  · intro C t ht
    apply le_min (response_range k f _ C t).2
    have hq : (classSize k a t : ℝ) ≤ Q := by exact_mod_cast ha t
    have hd' : 0 < (classSize k a t : ℝ) := by exact_mod_cast class_pos k a t
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun u ↦ K t u * J C u) (fun u _ ↦ hp C t u) (Finset.mem_univ t))
      (by positivity : 0 ≤ Q))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (hp C t t))
    simp [K,resample,J,ht,hd'.ne']
  · intro C t u hu
    simp only [A,mix,K,same_class k a t u hu]
  have h : singleMean k A ≤ Q * singleMean k (mix k K J) := by
    unfold singleMean
    rw [← expectation_const_mul]
    apply Span.mono_E
    intro C
    rw [← expectation_const_mul]
    exact Span.mono_E secrets fun _ ↦ min_le_right _ _
  rw [mix_mean k K J 1 hd] at h
  exact h

theorem circular_iff_cover (hl : Hard size) (i : ∀ j, Fin (size j)) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      ∃ A : ∀ j, Panel j, (∀ j, Cover j (F j) (i j) (A j)) ∧
        negligible (fun j ↦ ENNReal.ofReal (singleMean j (A j))) := by
  rw [circular_iff_pivot hl i]
  constructor
  · intro h B F hf
    choose A hc ha using fun j ↦ exists_cover j (F j) (i j)
    exact ⟨A,hc,negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (ha j)) (h B F hf)⟩
  intro h B F hf
  obtain ⟨A,hc,ha⟩ := h B F hf
  exact cover_small F i A hc ha

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

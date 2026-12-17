import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeRemainder

/-! # Circular security after removing arbitrary real subspaces of verifier responses -/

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

theorem remainder_transfer (hl : Hard depth) (B P : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) (U : ∀ j, Spaces j)
    (hu : ∀ j, Limited j (U j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal |pairRate j (F j) - remainderRate j (F j) (U j)|) := by
  choose u h using fun j ↦ remainder_bound j (F j) (U j)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (h j))
    (negligible_ofReal_add (uniform_small hl B F hf u) (part_small hl B P F hf U hu u))

theorem circular_iff_remainder (hl : Hard depth) (P : Polynomial ℕ)
    (U : ∀ j, Guess j → Spaces j) (hu : ∀ j f, Limited j (U j f) (P.eval j)) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal |remainderRate j (F j) (U j (F j))|) := by
  rw [circular_iff_pair hl]
  constructor
  · intro h B F hf
    refine negligible_of_le ?_ (negligible_ofReal_add
      (remainder_transfer hl B P F hf _ (fun j ↦ hu j (F j))) (h B F hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    have hn : 0 ≤ pairRate j (F j) := by
      rw [pair_as_mean]
      have hc (u : Context j) : 0 ≤ plantedMean j u.2.2.2 (checked j (F j) u) := by
        conv_lhs => rw [← expectation_const ($ᵗ Secret j) (0:ℝ)]
        apply Span.mono_E
        intro t
        conv_lhs => rw [← expectation_const ($ᵗ Matrix (Fin (dimension j)) (Fin (size j))
          (ZMod (modulus j))) (0:ℝ)]
        apply Span.mono_E
        intro C
        rcases checked_bit j (F j) u (plant j u.2.2.2 t C) t with h|h <;> norm_num [h]
      have hh : contextMean j (fun _ ↦ (0:ℝ)) = 0 := by
        simp only [contextMean,average,expectation_const]
      refine hh.ge.trans ?_
      exact Span.mono_E _ fun H ↦ Span.mono_E _ fun E ↦ Span.mono_E _ fun e ↦
        Span.mono_E _ fun s ↦ hc (H,E,e,s)
    have hb := abs_sub_le (remainderRate j (F j) (U j (F j))) (pairRate j (F j)) 0
    rwa [sub_zero,sub_zero,abs_of_nonneg hn,abs_sub_comm] at hb
  intro h B F hf
  refine negligible_of_le ?_ (negligible_ofReal_add
    (remainder_transfer hl B P F hf _ (fun j ↦ hu j (F j))) (h B F hf))
  intro j
  apply ENNReal.ofReal_le_ofReal
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl (le_abs_self _))

theorem remainder_zero (f : Guess k) :
    remainderRate k f (fun u ↦ panelSpace k (checked k f u)) = 0 := by
  have he (J : Panel k) : remainder k (panelSpace k J) J = 0 := by
    funext C t
    have hh : ((panelSpace k J).orthogonalProjectionOnto (profile k J C)).val =
        profile k J C :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        (⟨_,Submodule.subset_span (Set.mem_range_self C)⟩ : panelSpace k J))
    simp only [remainder,projected,hh,Pi.zero_apply]
    exact sub_self _
  have hz : expectation secrets (0 : Secret k → ℝ) = 0 := expectation_const _ 0
  simp only [remainderRate,he,plantedMean,singleMean,contextMean,average,Pi.zero_apply,
    expectation_const,hz,sub_self]

theorem pair_small_of_rank (hl : Hard depth) (B P : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j))
    (hr : ∀ j u, panelRank j (checked j (F j) u) ≤
      P.eval j * Fintype.card (Fin (size j) → ZMod (modulus j))) :
    negligible (fun j ↦ ENNReal.ofReal (pairRate j (F j))) := by
  have ht := remainder_transfer hl B P F hf
    (fun j u ↦ panelSpace j (checked j (F j) u)) hr
  refine negligible_of_le ?_ ht
  intro j
  rw [remainder_zero,sub_zero]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotChange

/-! # Resampling within arbitrary secret classes at the half-entropy threshold -/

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

variable {I : Type} (a : Secret k → I)

noncomputable def classSize (u : Secret k) :=
  (Finset.univ.filter fun t ↦ a t = a u).card

theorem class_pos (u : Secret k) : 0 < classSize k a u :=
  Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

noncomputable def resample : Weights k :=
  fun t u ↦ if a t = a u then (classSize k a u : ℝ)⁻¹ else 0

theorem resample_col (u : Secret k) : ∑ t, resample k a t u = 1 := by
  have hp : (classSize k a u : ℝ) ≠ 0 := by exact_mod_cast (class_pos k a u).ne'
  simp only [resample,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_inv_cancel₀ hp

theorem resample_symm (t u : Secret k) : resample k a t u = resample k a u t := by
  by_cases h : a t = a u
  · simp [resample,classSize,h]
  simp [resample,h,Ne.symm h]

theorem resample_row (t : Secret k) : ∑ u, resample k a t u = 1 := by
  simp_rw [resample_symm k a t]
  exact resample_col k a t

theorem resample_energy : massSq k (resample k a) =
    (Finset.univ.image a).card := by
  have hc (u : Secret k) : ∑ t, resample k a t u ^ 2 = (classSize k a u : ℝ)⁻¹ := by
    calc
      _ = ∑ t, resample k a t u * (classSize k a u : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro t _
        unfold resample
        split <;> simp [sq]
      _ = _ := by rw [← Finset.sum_mul,resample_col,one_mul]
  simp only [massSq,hc]
  rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := Finset.univ.image a)
    (fun i hi ↦ Finset.mem_image_of_mem _ hi)]
  trans ∑ _i ∈ Finset.univ.image a, (1:ℝ)
  · apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
    rw [← resample_row k a t,show (∑ u, resample k a t u) =
        ∑ u, if a u = a t then (classSize k a u : ℝ)⁻¹ else 0 from by simp [resample,eq_comm],
        ← Finset.sum_filter]
  simp

theorem resample_diffuse (r : ℕ)
    (h : (Finset.univ.image a).card ≤ r * Fintype.card (Y)) :
    Diffuse k (resample k a) r := by
  refine ⟨fun t u ↦ ?_,resample_col k a,?_⟩
  · unfold resample
    split <;> positivity
  rw [resample_energy]
  exact_mod_cast h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

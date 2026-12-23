import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedDetector

/-! # The remaining game on compressed views with many fixed points -/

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

open FormalProof4FHE.BlockBinary

/-- Count only successes missed by a given test on views with many fixed points. -/
noncomputable def missed (f : Guess k) (d : View k → Bool) :=
  baseMean k fun s v ↦
    if threshold k < ((fixedSet k f v).card : ℝ) ∧ d v = false ∧ s ∈ fixedSet k f v
    then 1 else 0

theorem missed_le (f : Guess k) (d : View k → Bool) :
    missed k f d ≤ packedRate k (putSignal k f) := by
  rw [packed_mean,missed]
  unfold baseMean
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro C
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  apply Span.mono_E
  intro s
  simp only [fixedSet,Finset.mem_filter,Finset.mem_univ,true_and]
  split
  · rename_i h
    rw [ite_eq_left h.2.2]
  · split <;> norm_num

theorem base_additive (J K : Secret k → View k → ℝ) :
    baseMean k J + baseMean k K = baseMean k (fun s v ↦ J s v + K s v) := by
  simp only [baseMean,expectation_add]

theorem missed_upper (f : Guess k) (d : View k → Bool) :
    packedRate k (putSignal k f) ≤ (1/2:ℝ)^k + (baseAccept k d + missed k f d) := by
  let J := fun s v ↦ if ((fixedSet k f v).card : ℝ) ≤ threshold k ∧ s ∈ fixedSet k f v
    then (1:ℝ) else 0
  have hj : baseMean k J ≤ (1/2:ℝ)^k := by
    apply base_light k J (by intros; unfold J; split <;> norm_num)
    intro v
    by_cases hv : ((fixedSet k f v).card : ℝ) ≤ threshold k
    · simp [J,hv]
    · simp [J,hv]
      unfold threshold
      positivity
  unfold baseAccept missed
  rw [base_additive]
  refine (base_split k J _ f ?_).trans (add_le_add hj le_rfl)
  intro s v
  by_cases hs : s ∈ fixedSet k f v
  · have hit := (Finset.mem_filter.mp hs).2
    by_cases he : ((fixedSet k f v).card : ℝ) ≤ threshold k
    · cases d v <;> simp [J,hit,hs,he,not_lt.mpr he]
    · cases d v <;> simp [J,hit,hs,he,lt_of_not_ge he]
  · have hn : putSignal k f s v ≠ s := fun h ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp [J,hn,hs]
    split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

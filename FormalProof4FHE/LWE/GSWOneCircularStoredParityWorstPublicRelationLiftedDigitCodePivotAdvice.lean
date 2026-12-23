import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotTranscript

/-! # A half-length advice bound on the actual transcript -/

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

abbrev Banks (I : Type) := HType → AType → Body k → I → Finder k

def Feasible {I : Type} (G : Banks k I) (a : ℕ) :=
  ∀ H E e x, SmallFinder k (G H E e x) a

noncomputable def bankHit {I : Type} (j : Fin N) (G : Banks k I) : KernelTrial k :=
  fun H E e C B ↦ if ∃ x, jointKernel k j C B (G H E e x C) then 1 else 0

theorem bank_bound {I : Type} [Fintype I] (j : Fin N) (G : Banks k I) (a r : ℕ)
    (hg : Feasible k G a) (hr : Fintype.card I ≤ r * Fintype.card (Y)) :
    jointMean k (bankHit k j G) ≤ (r:ℝ) * peak k a := by
  have he : average k (fun _ _ _ ↦ (r:ℝ) * peak k a) = (r:ℝ) * peak k a := by
    simp only [average,expectation_const]
  refine le_trans ?_ he.le
  exact Span.mono_E _ fun H ↦ Span.mono_E _ fun E ↦ Span.mono_E _ fun e ↦
    hidden_budget k j (G H E e) a r (hg H E e) hr

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem bank_small (hl : Hard depth) (P R' : Polynomial ℕ)
    {I : ℕ → Type} [∀ j, Fintype (I j)] (l : ∀ j, Fin (dimension j))
    (G : ∀ j, Banks j (I j)) (hg : ∀ j, Feasible j (G j) (P.eval j))
    (hr : ∀ j, Fintype.card (I j) ≤ R'.eval j * Fintype.card (Fin (size j) → ZMod (modulus j))) :
    negligible (fun j ↦ ENNReal.ofReal (jointMean j (bankHit j (l j) (G j)))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal
    (bank_bound j _ _ _ _ (hg j) (hr j))) (scaled R' (peak_small hl P))

abbrev Shifts (I : Type) := HType → AType → Body k → I → Body k

def tryShifts {I : Type} (f : Guess k) (v : Y) (j : Fin N) (z : Shifts k I) : Banks k I :=
  fun H E e x ↦ answerAt k f v j H E e (z H E e x)

theorem shifts_small (hl : Hard depth) (P R' : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (P.eval j))
    (i : ∀ j, Fin (size j)) (l : ∀ j, Fin (dimension j))
    {I : ℕ → Type} [∀ j, Fintype (I j)] (z : ∀ j, Shifts j (I j))
    (hr : ∀ j, Fintype.card (I j) ≤ R'.eval j * Fintype.card (Fin (size j) → ZMod (modulus j))) :
    negligible (fun j ↦ ENNReal.ofReal (jointMean j (bankHit j (l j)
      (tryShifts j (F j) (pivot (i j)) (l j) (z j))))) :=
  bank_small hl (feedPoly+P) R' l _ (fun j H E e _x ↦
    answer_gates j _ _ _ H E e _ P (hf j)) hr

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

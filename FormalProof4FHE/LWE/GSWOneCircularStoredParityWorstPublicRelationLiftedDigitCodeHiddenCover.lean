import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenOverflow

/-! # A partial list criterion for the original fresh GSW game -/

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
variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))
local notation "IndexSet" m:arg => ((Fin D → R) × Fin m)
local notation "Lists" m:arg => (HType → AType → Body k → IndexSet m → Finder k)

open Lift.Full.Leakage.Slice.Cycle (scaled)

abbrev PartialLists (m : ℕ) := Lists m

theorem hidden_load_iff_overflow (hl : Hard shorter) (B P : Polynomial ℕ)
    (sets : ∀ i, Finset (Fin (dimension i))) (l : ∀ i, Fin (dimension i))
    (hj : ∀ i, l i ∉ sets i) (plan : ∀ i, Plan i) (G : ∀ i, MatrixReader i)
    (menu : ∀ i, PartialLists i (P.eval i))
    (hm : ∀ i H E e a, SmallFinder i (menu i H E e a) (B.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (hiddenLoad i (sets i) (l i) (plan i) (G i))) ↔
    negligible (fun i ↦ ENNReal.ofReal (overflow i (sets i) (l i) (plan i) (G i) (menu i))) := by
  constructor
  · exact fun h ↦ negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
      (overflow_le i _ _ _ _ _)) h
  intro h
  obtain ⟨ε,hε,he⟩ := compatible_uniform hl B sets l hj
  refine negligible_of_le ?_ (negligible_ofReal_add h (scaled P hε))
  intro i
  exact ENNReal.ofReal_le_ofReal (hidden_cover_bound i _ _ _ _ _
    (fun H E e a ↦ he i _ (hm i H E e a)))

theorem circular_of_partial_lists (hl : Hard shorter) (plan : ∀ i, Plan i)
    (sets : ∀ i, Fin (dimension i) → Finset (Fin (dimension i)))
    (hj : ∀ i a, a ∉ sets i a)
    (cover : ∀ (A : Polynomial ℕ) (G : ∀ i, MatrixReader i), (∀ i, Reads i (G i) (A.eval i)) →
      ∀ l : ∀ i, Fin (dimension i),
        ∃ (B P : Polynomial ℕ) (menu : ∀ i, PartialLists i (P.eval i)),
          (∀ i H E e a, SmallFinder i (menu i H E e a) (B.eval i)) ∧
          ∀ i C H E e, (solvedVectors i (plan i) (l i) (G i) C H E e).card ≤ capacity i +
            (acceptedList i (sets i (l i)) (l i) (menu i H E e) C).card) :
    Circular := by
  apply (circular_iff_hidden_load hl plan sets hj).mpr
  intro A G hg l
  obtain ⟨B,P,menu,hm,hc⟩ := cover A G hg l
  apply (hidden_load_iff_overflow hl B P (fun i ↦ sets i (l i)) l (fun i ↦ hj i (l i))
    plan G menu hm).mpr
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
    (few_uncovered i _ _ _ _ _ (hc i))) DiscreteGaussianTail.half_pow_negligible

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

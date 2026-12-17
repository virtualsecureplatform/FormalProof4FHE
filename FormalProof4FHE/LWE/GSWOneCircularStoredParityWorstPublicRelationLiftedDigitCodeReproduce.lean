import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeMatched

/-! # A sufficient condition using the second answer on winning pairs -/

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



def Bounded {r : ℕ} (G : Strategies k r) (a : ℕ) :=
  ∀ H E e s i, SmallFinder k (G H E e s i) a

theorem match_small (hs : UniformSIS) (B A P : Polynomial ℕ)
    (F : ∀ j, Guess j) (G : ∀ j, Strategies j (P.eval j))
    (hf : ∀ j, Fits j (F j) (B.eval j)) (hg : ∀ j, Bounded j (G j) (A.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (matchRate j (F j) (G j))) := by
  choose H E e he using fun j ↦ fix_coins j (F j) (G j)
  refine negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (he j))
    (one_opening_secure hs (extractPoly (feedPoly+B+A)) P _ ?_)
  intro j s l i
  apply extract_gates j _ _ (feedPoly+B+A) _ _ i
  · intro u
    rw [Polynomial.eval_add]
    exact (decode_gates j (fun _ ↦ true) (F j) id (fun _ ↦ (Correction.Affine.genuine j).1)
      (residual j) (H j) (E j) (e j) 0 s B (hf j) u).budget (Nat.le_add_right _ _)
  · intro u
    rw [Polynomial.eval_add]
    exact (hg j (H j) (E j) (e j) s l u).budget (Nat.le_add_left _ _)

/-- Only an inverse-polynomial fraction of wins needs to be reproduced. -/
def Reproducible : Prop :=
  ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
    ∃ (A P T : Polynomial ℕ) (G : ∀ j, Strategies j (P.eval j)) (loss : ℕ → ℝ),
      (∀ j, Bounded j (G j) (A.eval j)) ∧
      negligible (fun j ↦ ENNReal.ofReal (loss j)) ∧
      ∀ j, pairRate j (F j) ≤ ((T.eval j : ℕ) : ℝ) * matchRate j (F j) (G j) + loss j

theorem circular_of_reproducible (hl : Hard depth) (h : Reproducible) : Circular := by
  apply (circular_iff_pair hl).mpr
  intro B F hf
  obtain ⟨A,P,T,G,loss,hg,hn,hu⟩ := h B F hf
  have hc := Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle.scaled
    T (match_small (uniformSIS_of_binary hl) B A P F G hf hg)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (hu j)) (negligible_ofReal_add hc hn)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

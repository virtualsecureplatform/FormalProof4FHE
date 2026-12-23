import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeCheckPair

/-! # Fresh GSW and two separately computed openings of a planted challenge -/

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



theorem pair_bounds (f : Guess k) :
    paired k (rightAnswer k f) ≤ pairRate k f ∧ pairRate k f ≤ paired k (verifies k f) := by
  constructor <;> unfold paired twins pairRate average <;>
    apply Span.mono_E <;> intro H <;>
    apply Span.mono_E <;> intro E <;>
    apply Span.mono_E <;> intro e <;>
    apply Span.mono_E <;> intro s <;>
    apply Span.mono_E <;> intro t
  all_goals
    by_cases h : s = t
    · simp [h]
    rw [ite_eq_right h,ite_eq_right h]
    apply Span.mono_E
    intro C
    have hm := pair_point k f H E e (plant k s t C) s t h (plant_eq k s t h C)
    first | exact hm.1 | exact hm.2

open Correction.Affine.Rigidity.Public.Rows.Projection

theorem circular_iff_pair (hl : Hard depth) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (pairRate j (F j))) := by
  have hd : Hard size := Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix.raise
    depth_size Tangent.Clique.Direct.Reorder.Block.fits hl
  constructor
  · intro hc B F hf
    refine negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (pair_bounds j _).2) ?_
    apply baseline_decay
    · intros; unfold verifies; split <;> simp
    have hu := (circular_iff_modular hd).mp hc B F hf
    refine negligible_of_le ?_ (negligible_ofReal_add hu (peak_small hl (feedPoly+B)))
    intro j
    apply ENNReal.ofReal_le_ofReal
    change planted j (F j) ≤ _
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans
      (by rw [abs_sub_comm]; exact verification j _ B (hf j)))
  intro h
  apply (circular_iff_paired hd).mpr
  intro B F hf
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (pair_bounds j _).1) (h B F hf)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

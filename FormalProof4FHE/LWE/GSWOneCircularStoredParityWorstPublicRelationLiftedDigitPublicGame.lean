import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitLocal

/-! # An equivalent two-view collision game with public verification -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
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

open Correction.Affine.Lossy (noise flood negligible_noise)
local notation "slope" => Prod.fst (Correction.Affine.genuine k)

open Correction.Affine.Rigidity.Public
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open IntervalCover.Circuit.Gates.Validation
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (BatchSize)
attribute [local instance] response_dim

noncomputable def exactAnswer (f : Guess k) (s : Secret k) (X : Batch k) : ℝ :=
  if f (save X) = s then 1 else 0

theorem exact_average (f : Guess k) :
    oneView k (exactAnswer k f) = packedRate k (aligned k f) := by
  rw [packed_eq]
  unfold oneView integrate
  apply congrArg (expectation _)
  funext H
  apply congrArg (expectation _)
  funext C
  apply congrArg (expectation _)
  funext E
  apply congrArg (expectation _)
  funext e
  simp only [exactAnswer,hit,marked,base,aligned_save,drawBatch,variant,setup]
  apply congrArg (expectation _)
  funext s
  congr 1

set_option maxHeartbeats 1000000 in
theorem open_upper (f g : Guess k) :
    openPair k f g ≤ packedRate k (aligned k f) + conflictRate k (fun _ ↦ f) + loss k := by
  refine le_trans (b := oneView k (fun _ X ↦ if opens k f X then 1 else 0)) ?_ ?_
  · apply Span.mono_E
    intro H
    apply Span.mono_E
    intro C
    apply Span.mono_E
    intro E
    exact Span.mono_E _ fun e ↦ first_marginal k f g H C E e
  refine le_trans ?_ (add_le_add le_rfl (miss_bound k))
  rw [← exact_average,detected_eq,← one_add,← one_add]
  apply one_mono
  intro s X
  have he : 0 ≤ exactAnswer k f s X := by unfold exactAnswer; split <;> norm_num
  have hd : 0 ≤ detected k (fun _ ↦ f) s X := by unfold detected; split <;> norm_num
  have hm : 0 ≤ miss k s X := by unfold miss; split <;> norm_num
  split
  next h =>
    by_cases hx : X ∈ support (freshKey s)
    · by_cases hs : s = f (save X)
      · rw [exactAnswer,ite_eq_left hs.symm]
        exact (le_add_of_nonneg_right hd).trans (le_add_of_nonneg_right hm)
      rw [detects k (fun _ ↦ f) s X hx h hs]
      exact (le_add_of_nonneg_left he).trans (le_add_of_nonneg_right hm)
    rw [miss,ite_eq_right hx]
    exact le_add_of_nonneg_left (add_nonneg he hd)
  exact add_nonneg (add_nonneg he hd) hm

theorem open_secure (hl : Hard size) (hc : Circular) (B : Polynomial ℕ)
    (F G : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (openPair j (F j) (G j))) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl
  have hp : negligible (fun j ↦ ENNReal.ofReal (packedRate j (aligned j (F j)))) := by
    refine negligible_of_le ?_ (negligible_ofReal_add (transfer hl B F hf)
      ((circular_iff_oneWay hn).mp hc B F hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (open_upper j _ _))
    (negligible_ofReal_add (negligible_ofReal_add hp
      (binding hl B (fun j _ ↦ F j) (fun j _ ↦ hf j))) loss_negligible)

theorem circular_iff_openings (hl : Hard size) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (openPair j (F j) (F j))) := by
  constructor
  · exact fun hc B F hf ↦ open_secure hl hc B F F hf
  intro h
  apply (circular_iff_double hl).mpr
  intro B G hg
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (double_le_openPair j (G j)))
    (h B (fun j ↦ reader j (G j)) (fun j ↦ small j _ (hg j)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse

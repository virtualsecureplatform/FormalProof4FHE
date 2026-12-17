import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedAllowance

/-! # Growth of capped mass for feedback iteration -/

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

open Correction.Affine.Digits
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Distinct (Seeds)
open Sampler.Gates (Generator)
open Sampler.Counting (refRate)
open Filter
open scoped Topology

variable (p : Plan k) (f : Guess k)

def walk (t : ℕ) : Generator k := fun v ↦ (Feedback.step k p f v)^[t]

noncomputable def captured (t : ℕ) (s : Secret k) (v : View k) :=
  Sampler.Capped.mass (Feedback.step k p f v) (walk k p f t v)
    (allowance k (walk k p f t) s v)

theorem captured_nn (t : ℕ) (s : Secret k) (v : View k) :
    0 ≤ captured k p f t s v :=
  Sampler.Capped.nonneg _ _ _ (allowance_nn k _ _ _)

theorem walk_growth {i t : ℕ} (hi : i ≤ t) (v : View k) (y : Secret k)
    (hy : Feedback.step k p f v y = y) :
    Sampler.prob (walk k p f i v) y ≤ Sampler.prob (walk k p f t v) y := by
  unfold Sampler.prob walk
  apply Finset.expect_le_expect
  intro a _
  split
  next ha =>
    have he : (Feedback.step k p f v)^[t] a = y := by
      rw [← Nat.sub_add_cancel hi,Function.iterate_add_apply,ha]
      exact Function.iterate_fixed hy _
    rw [ite_eq_left he]
  split <;> norm_num

theorem captured_growth {i t : ℕ} (hi : i ≤ t) (s : Secret k) (v : View k)
    (hs : Feedback.step k p f v s = s) :
    captured k p f i s v ≤ captured k p f t s v := by
  apply Finset.sum_le_sum
  intro y hy
  refine min_le_min (walk_growth k p f hi v y (Finset.mem_filter.mp hy).2) ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (walk_growth k p f hi v s hs)
    (by unfold threshold; positivity)) le_rfl

theorem captured_secure (hl : Hard size) (P T : Polynomial ℕ)
    (F : ∀ j, Guess j) (plan : ∀ j, Plan j) (hf : ∀ j, Fits j (F j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      (baseMean j (captured j (plan j) (F j) (T.eval j)))) := by
  apply allowance_secure F plan (fun j ↦ walk j (plan j) (F j) (T.eval j)) P
    (Feedback.Gates.budget P T) hl hf
  intro j a l
  rw [Feedback.Gates.eval]
  exact Feedback.Gates.output j _ _ (hf j) _ _ l

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

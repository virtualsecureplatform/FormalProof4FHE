import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotLikelihood

/-! # Counting signal replacements compatible with the same answer -/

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

def replaceSignal (f : Guess k) (v : Y) (j : Fin N) : Banks k (Secret k) :=
  tryShifts k f v j (fun _ _ _ u ↦ sig u)

def uniformPrior : Prior k (Secret k) := fun _ _ _ ↦ secrets

noncomputable def copies (f : Guess k) (v : Y) (j : Fin N) (H : HType)
    (E : AType) (e : Body k) (C : CType) (t : Secret k) :=
  (Finset.univ.filter (fun u ↦ answerAt k f v j H E e (sig u) C = t)).card

theorem copies_law (f : Guess k) (v : Y) (j : Fin N) (H : HType) (E : AType)
    (e : Body k) (C B : CType) (h : ∃! t, jointKernel k j C B t) :
    likelihood k j (replaceSignal k f v j) (uniformPrior k) H E e C B =
      (copies k f v j H E e C (Classical.choose h) : ℝ) / Q^2 := by
  have he (u : Secret k) : jointKernel k j C B u ↔ u = Classical.choose h :=
    ⟨(Classical.choose_spec h).2 u,fun hu ↦ hu.symm ▸ (Classical.choose_spec h).1⟩
  unfold likelihood uniformPrior
  rw [SquaredBias.expectation_uniform_eq_sum_div,size_identity]
  congr 1
  trans ∑ u, if answerAt k f v j H E e (sig u) C = Classical.choose h then (1:ℝ) else 0
  · apply Finset.sum_congr rfl
    intro u _
    exact if_congr (he _) rfl rfl
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

noncomputable def fewCopies (f : Guess k) (v : Y) (j : Fin N) (r : ℕ) : KernelTrial k :=
  fun H E e C B ↦ if h : ∃! t, jointKernel k j C B t then
    if (r:ℝ) * copies k f v j H E e C (Classical.choose h) < Q then
      trueWin k f v j H E e C B else 0
    else 0

theorem few_eq (f : Guess k) (v : Y) (j : Fin N) (r : ℕ) :
    fewCopies k f v j r =
      scarce k f v j (replaceSignal k f v j) (uniformPrior k) r := by
  funext H E e C B
  unfold fewCopies scarce
  split
  next h =>
    rw [copies_law k f v j H E e C B h]
    have hs (x : ℝ) : (r:ℝ) * Q * (x/Q^2) < 1 ↔ (r:ℝ) * x < Q := by
      field_simp
    exact if_congr (hs _).symm rfl rfl
  next h => simp only [trueWin,dite_eq_right h,ite_self]

theorem few_bounds (f : Guess k) (v : Y) (j : Fin N) (r : ℕ)
    (P : Polynomial ℕ) (hf : Fits k f (P.eval k)) :
    jointMean k (fewCopies k f v j r) ≤ kernelRate k f v j ∧
    kernelRate k f v j ≤ jointMean k (fewCopies k f v j r) +
      (r:ℝ) * peak k ((feedPoly+P).eval k) := by
  rw [few_eq]
  exact scarce_bounds k f v j _ _ _ r (fun H E e u ↦
    answer_gates k f v j H E e (sig u) P hf)

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem circular_iff_few (hl : Hard size) (hd : Hard depth)
    (i : ∀ j, Fin (size j)) (R' : Polynomial ℕ) :
    Circular ↔ ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (P.eval j)) →
      ∀ l : ∀ j, Fin (dimension j), negligible (fun j ↦ ENNReal.ofReal
        (jointMean j (fewCopies j (F j) (pivot (i j)) (l j) (R'.eval j)))) := by
  rw [circular_iff_joint_kernel hl i]
  constructor
  · intro h P F hf l
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal
      (few_bounds j _ _ _ _ P (hf j)).1) (h P F hf l)
  intro h P F hf l
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal
    (few_bounds j _ _ _ _ P (hf j)).2)
    (negligible_ofReal_add (h P F hf l) (scaled R' (peak_small hd (feedPoly+P))))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeCovered

/-! # Replay with public challenges and bounded arbitrary secret advice -/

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



abbrev Proposals := HType → AType → Body k → Key → Fin (capacity k) → Body k

def replay (f : Guess k) (z : Proposals k) : Answers k :=
  fun H E e p i ↦ query k f H E e p (z H E e p i)

theorem predict_query (f : Guess k) (H : HType) (E : AType) (e : Body k)
    (C : CType) (s : Secret k) :
    predict k f H E e s C = query k f H E e (C,imageOf k C s) (residual k s) := by
  rw [predict_eq]
  simp only [query,observe,variant,common,Prod.mk_add_mk,add_zero]

/-- Success with a genuine answer reproduced by at least one proposed offset. -/
noncomputable def reproduced (f : Guess k) (z : Proposals k) :=
  average k fun H E e ↦ expectation ($ᵗ Key) fun p ↦
    (∑ s ∈ fiber k p.1 p.2,
      if ∃ i, query k f H E e p (z H E e p i) = query k f H E e p (residual k s)
      then scoreAt k f H E e p (residual k s) else 0) / (fiber k p.1 p.2).card

theorem reproduced_eq (f : Guess k) (z : Proposals k) :
    reproduced k f z = coveredRate k f (replay k f z) := by
  unfold reproduced coveredRate
  apply congrArg (average k)
  funext H E e
  apply congrArg (expectation _)
  funext p
  unfold conditional
  apply congrArg (fun x : ℝ ↦ x / (fiber k p.1 p.2).card)
  apply Finset.sum_congr rfl
  intro s hs
  simp only [creditFor,listed,replay,predict_query,(Finset.mem_filter.mp hs).2,
    scoreAt,ite_and]

theorem reproduced_small (hl : Hard depth) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (Zs : ∀ j, Proposals j) (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (reproduced j (F j) (Zs j))) := by
  simp_rw [reproduced_eq]
  exact covered_small hl B F _ hf

/-- Any encoding into at most n/2 − k bits can depend on the entire experiment.
The decoder receives all public data in addition to this encoding. -/
def Encodable (f : Guess k) (g : Answers k) :=
  ∀ (H : HType) (E : AType) (e : Body k) (C : CType) (s : Secret k),
    let a := query k f H E e (C,imageOf k C s) (residual k s)
    imageOf k C a = imageOf k C s → ∃ i, g H E e (C,imageOf k C s) i = a

theorem encoded_eq (f : Guess k) (g : Answers k) (h : Encodable k f g) :
    assisted k f = coveredRate k f g := by
  unfold assisted coveredRate
  apply congrArg (average k)
  funext H E e
  rw [score_eq]
  apply congrArg (expectation _)
  apply congrArg (conditional k)
  funext C s
  simp only [scoreAt,creditFor,predict_query,listed]
  exact if_congr (iff_and_self.mpr (h H E e C s)) rfl rfl

theorem encodable_small (hl : Hard depth) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) (hg : ∀ j, ∃ g, Encodable j (F j) g) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  choose G hG using hg
  refine negligible_of_le ?_ (negligible_ofReal_add (assisted_transfer hl B F hf)
    (covered_small hl B F G hf))
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [← encoded_eq j _ _ (hG j)]
  exact sub_le_iff_le_add.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanel

/-! # Uniform matrix bound for the actual paired verifier -/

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

abbrev Context := HType × AType × Body k × Secret k

noncomputable def checked (f : Guess k) (u : Context k) : Panel k :=
  fun C t ↦ checkPair k f u.1 u.2.1 u.2.2.1 C u.2.2.2 t

def evaluateAt (f : Guess k) (u : Context k) (t : Secret k) : Finder k :=
  fun C ↦ query k f u.1 u.2.1 u.2.2.1 (C,imageOf k C u.2.2.2) (residual k t)

theorem evaluation_small (f : Guess k) (u : Context k) (t : Secret k) (B : Polynomial ℕ)
    (hf : Fits k f (B.eval k)) :
    SmallFinder k (evaluateAt k f u t) ((feedPoly+B).eval k) :=
  fixed_fits k f u.1 u.2.1 u.2.2.1 (residual k t) B hf u.2.2.2

theorem uniform_check (f : Guess k) (u : Context k) :
    ∃ t, singleMean k (checked k f u) ≤
      collisionRate k (evaluateAt k f u u.2.2.2) (evaluateAt k f u t) := by
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ
    (fun x ↦ collisionRate k (evaluateAt k f u u.2.2.2) (evaluateAt k f u x))
    Finset.univ_nonempty
  refine ⟨t,?_⟩
  rw [singleMean,swap matrices secrets]
  conv_rhs => rw [← expectation_const secrets (collisionRate k _ _)]
  apply Span.mono_E
  intro x
  refine le_trans ?_ (ht x (Finset.mem_univ _))
  rw [collisionRate,Fintype.expect_eq_sum_div_card,← SquaredBias.expectation_uniform_eq_sum_div]
  apply Span.mono_E
  intro C
  simp only [checked,checkPair]
  split
  next h =>
    have hc : collide k (evaluateAt k f u u.2.2.2) (evaluateAt k f u x) C :=
      ⟨h.2.2,h.1.trans h.2.1.symm⟩
    rw [ite_eq_left hc]
  split <;> norm_num

theorem uniform_small (hl : Hard depth) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) (U : ∀ j, Context j) :
    negligible (fun j ↦ ENNReal.ofReal (singleMean j (checked j (F j) (U j)))) := by
  choose t ht using fun j ↦ uniform_check j (F j) (U j)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (ht j))
    (collision_secure hl (feedPoly+B) _ _
      (fun j ↦ evaluation_small j _ _ _ B (hf j)) (fun j ↦ evaluation_small j _ _ _ B (hf j)))

theorem checked_bit (f : Guess k) (u : Context k) (C : CType) (t : Secret k) :
    checked k f u C t = 0 ∨ checked k f u C t = 1 := by
  simp only [checked,checkPair]
  split <;> simp

theorem checked_diag (f : Guess k) (u : Context k) (C : CType) :
    checked k f u C u.2.2.2 = 0 := by simp [checked,checkPair,Accept]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

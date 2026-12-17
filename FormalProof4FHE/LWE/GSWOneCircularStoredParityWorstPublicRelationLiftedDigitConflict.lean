import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitDouble

/-! # Detecting a second public opening with the first secret fixed -/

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

def tests (f : Guess k) (v : View k) := Rows.accepts k (raw k v) (f v)

theorem test_gates (f : Guess k) (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    Builds (Circuit.wires k) {fun v ↦ decide (tests k f v)} ((checkPoly B).eval k) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hw : BatchSize (Circuit.wires k) W (raw k) 0 := by
    constructor
    · intro i j
      apply Builds.wires
      rintro _ ⟨u,rfl⟩
      exact ⟨_,⟨(some i,j,u),rfl⟩,rfl⟩
    · intro j
      apply Builds.wires
      rintro _ ⟨u,rfl⟩
      exact ⟨_,⟨(none,j,u),rfl⟩,rfl⟩
  have h := every (fun j : Fin (Rows.rows k) ↦ fun v : View k ↦
    (LatticeCrypto.centeredRepr ((raw k v).2 (Rows.index k j) -
      StoredParity.center (native k) pub (raw k v).1 (f v) (Rows.index k j))).natAbs ≤ wideRadius k)
    (fun j ↦ interval hq (residue (native k) pub hq hw hf (Rows.index k j)) (wideRadius k))
  have hz (s : Secret k) (j : Fin (Rows.rows k)) : sig s (Rows.index k j) = 0 :=
    GSWMixedRandomization.jointSignal_public _ _ (Fin.castLE (Rows.available k) j)
  simp only [StoredParity.center,Pi.add_apply,hz,add_zero,Fintype.card_fin] at h
  have hr : Rows.rows k ≤ M := by
    simpa using Fintype.card_le_of_injective _ (Rows.index k).injective
  rw [check_eval]
  have ht := h.budget (Nat.mul_le_mul_right _ hr)
  convert ht using 1
  congr 1
  funext x
  exact decide_eq_decide.mpr Iff.rfl
  rfl

def conflict (s : Secret k) (f : Guess k) (v : View k) :=
  tests k (fun _ ↦ s) v ∧ tests k f v ∧ s ≠ f v

noncomputable def flag (s : Secret k) (f : Guess k) : Guess k :=
  fun v i ↦ if conflict k s f v then s i else !(s i)

theorem flag_eq (s : Secret k) (f : Guess k) (v : View k) :
    flag k s f v = s ↔ conflict k s f v := by
  by_cases h : conflict k s f v
  · simp only [h,iff_true]
    funext i
    simp [flag,h]
  simp only [h,iff_false]
  intro he
  have hi := congrFun he 0
  cases hs : s 0 <;> simp [flag,h,hs] at hi

noncomputable def flagCost (B : Polynomial ℕ) :=
  checkPoly B + checkPoly B + 1 +
    Tangent.Clique.Direct.Flip.Original.size * (B + 0 + 1 + 1) + 1

theorem flag_gates (s : Secret k) (f : Guess k) (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    Fits k (flag k s f) ((flagCost B).eval k) := by
  have ha := test_gates k (fun _ ↦ s) B
    (fun i ↦ (Builds.constant _ (s i)).budget (Nat.zero_le _))
  have hb := test_gates k f B hf
  have he := every (fun j : Fin N ↦ fun v : View k ↦ s j = f v j)
    (fun j ↦ combine (hf j) (Builds.constant _ (s j)) (fun x y ↦ decide (y = x)))
  rw [Fintype.card_fin] at he
  intro i
  simp only [flagCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_zero,Tangent.Clique.Direct.Flip.Original.size_eq]
  have hh := combine (combine ha hb (· && ·)) he
    (fun x y ↦ if x && !y then s i else !(s i))
  convert hh using 1
  congr 1
  funext v
  simp [flag,conflict,funext_iff,and_assoc]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse

import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeExactPair

/-! # Public verification of distinct openings in the planted experiment -/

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



noncomputable def verifies (f : Guess k) : Trial k := fun H E e C s ↦
  if imageOf k C (predict k f H E e s C) = imageOf k C s then 1 else 0

def Accept (p : Key) (a b : Secret k) : Prop :=
  imageOf k p.1 a = p.2 ∧ imageOf k p.1 b = p.2 ∧ a ≠ b

theorem accept_sis (p : Key) (a b : Secret k) (h : Accept k p a b) :
    let v : Fin N → R := binaryEmbed a - binaryEmbed b
    v ≠ 0 ∧ (∀ i, v i = 0 ∨ v i = 1 ∨ v i = -1) ∧ v ᵥ* p.1 = 0 := by
  refine ⟨?_,?_,?_⟩
  · intro hz
    apply h.2.2
    apply Disclosure.Selective.delta_injective k b
    unfold Disclosure.Selective.delta
    rw [hz,sub_self]
  · intro i
    cases ha : a i <;> cases hb : b i <;> simp [binaryEmbed,ha,hb]
  have he := h.1.trans h.2.1.symm
  unfold imageOf at he
  rw [sub_vecMul,he,sub_self]

noncomputable def checkPair (f : Guess k) (H : HType) (E : AType) (e : Body k)
    (C : CType) (s t : Secret k) : ℝ :=
  let p := (C,imageOf k C s)
  if Accept k p (query k f H E e p (residual k s)) (query k f H E e p (residual k t))
    then 1 else 0

noncomputable def pairRate (f : Guess k) :=
  average k fun H E e ↦ expectation secrets fun s ↦ expectation secrets fun t ↦
    if s = t then 0 else expectation ($ᵗ CType) fun C ↦ checkPair k f H E e (plant k s t C) s t

theorem pair_point (f : Guess k) (H : HType) (E : AType) (e : Body k)
    (C : CType) (s t : Secret k) (hne : s ≠ t) (h : imageOf k C s = imageOf k C t) :
    rightAnswer k f H E e C s * rightAnswer k f H E e C t ≤ checkPair k f H E e C s t ∧
    checkPair k f H E e C s t ≤ verifies k f H E e C s * verifies k f H E e C t := by
  simp only [rightAnswer,checkPair,verifies,predict_query,h]
  let p := (C,imageOf k C t)
  let a := query k f H E e p (residual k s)
  let b := query k f H E e p (residual k t)
  change (if a = s then (1:ℝ) else 0) * (if b = t then 1 else 0) ≤
      (if Accept k p a b then 1 else 0) ∧
    (if Accept k p a b then (1:ℝ) else 0) ≤
      (if imageOf k C a = imageOf k C t then 1 else 0) *
      (if imageOf k C b = imageOf k C t then 1 else 0)
  by_cases hv : Accept k p a b
  · rw [ite_eq_left hv,ite_eq_left (show imageOf k C a = imageOf k C t from hv.1),
      ite_eq_left (show imageOf k C b = imageOf k C t from hv.2.1)]
    split_ifs <;> norm_num
  have hn : a = s → b ≠ t := fun ha hb ↦ hv (by rw [ha,hb]; exact ⟨h,rfl,hne⟩)
  rw [ite_eq_right hv]
  constructor
  · by_cases ha : a = s
    · rw [ite_eq_right (hn ha),mul_zero]
    rw [ite_eq_right ha,zero_mul]
  exact mul_nonneg (by split <;> norm_num) (by split <;> norm_num)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

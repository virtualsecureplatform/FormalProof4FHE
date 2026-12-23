import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitPublicGame
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveRelations

/-! # Removing the body and gadget columns from the collision witness -/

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

open TFHE.NoiseBounds LatticeCrypto
local notation "J" => Fin (Rows.rows k)

/-- Only the two binary answers and the public mask prefix enter this vector. -/
def relation (X : Batch k) (a b : Secret k) : Fin N ⊕ J → R :=
  Sum.elim (binaryEmbed a - binaryEmbed b)
    ((binaryEmbed b ᵥ* X.1 - binaryEmbed a ᵥ* X.1) ∘ Rows.index k)

theorem relation_kernel (X : Batch k) (a b : Secret k) :
    Rows.systematic k X *ᵥ relation k X a b = 0 := by
  let z : J → R := (binaryEmbed b ᵥ* X.1 - binaryEmbed a ᵥ* X.1) ∘ Rows.index k
  have he : relation k X a b = Sum.elim (binaryEmbed a) z -
      Sum.elim (binaryEmbed b) (0 : J → R) := by
    funext i
    cases i <;> simp [relation,z]
  rw [he,Matrix.mulVec_sub,Rows.evaluate,Rows.evaluate]
  funext j
  simp [z]

theorem relation_ne (X : Batch k) (a b : Secret k) (h : a ≠ b) :
    relation k X a b ≠ 0 := by
  intro he
  apply h
  apply Disclosure.Selective.delta_injective k b
  have hx : Disclosure.Selective.delta k b a = 0 := by
    funext i
    exact congrFun he (inl i)
  rw [hx]
  simp [Disclosure.Selective.delta]

theorem short_prefix (X : Batch k) (a b : Secret k)
    (ha : Rows.accepts k X a) (hb : Rows.accepts k X b) :
    ∀ i, (centeredRepr (relation k X a b i)).natAbs ≤ wideRadius k + wideRadius k := by
  have hu : (centeredRepr (1:R)).natAbs ≤ wideRadius k := by
    have h := centeredRepr_natCast_natAbs_le (q := modulus k) 1
    rw [Nat.cast_one] at h
    exact h.trans (Nat.succ_le_of_lt (by unfold wideRadius GSWOneCircular.weight radius; positivity))
  have hz : (centeredRepr (0:R)).natAbs ≤ wideRadius k := by
    simpa using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans (Nat.zero_le (wideRadius k))
  intro i
  cases i with
  | inl i =>
    apply (centeredRepr_sub_natAbs_le _ _).trans
    exact Nat.add_le_add (by unfold binaryEmbed; split <;> assumption)
      (by unfold binaryEmbed; split <;> assumption)
  | inr i =>
    have h := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (ha i) (hb i))
    simp only [Function.comp_apply,Pi.sub_apply,sub_sub_sub_cancel_left] at h
    exact h

theorem extract_relation (f g : Guess k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (s t : Secret k)
    (ht : counts k C s = counts k C t)
    (hd : diverge k f g (drawBatch k H C E s e) (drawBatch k H C E t e)) :
    let X := drawBatch k H C E s e
    let Y := drawBatch k H C E t e
    let z := relation k X (f (save X)) (g (save Y))
    z ≠ 0 ∧ Rows.systematic k X *ᵥ z = 0 ∧
      ∀ i, (centeredRepr (z i)).natAbs ≤ wideRadius k + wideRadius k :=
  ⟨relation_ne k _ _ _ hd.2.2,relation_kernel k _ _ _,
    short_prefix k _ _ _ hd.1 ((same_prefix k H C E e s t ht _).mpr hd.2.1)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse

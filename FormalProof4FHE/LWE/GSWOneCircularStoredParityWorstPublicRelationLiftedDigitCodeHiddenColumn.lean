import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanelCount

/-! # One LWE column tests agreement outside an arbitrary set of rows -/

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

open Correction.Affine.Digits.Feedback (Plan delta)
open FormalProof4FHE.BlockBinary

open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto TFHE.NoiseBounds
local notation "V" => Fin N → R
local notation "U" => Fin (size k - 1)
local notation "A0" => Matrix U (Fin N) R
local notation "Challenge" => A0 × (Fin N → R)
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "smallErr" => ProbComp.sampleIID N chi
local notation "smallLWE" => binary (size k - 1) N chi
local notation "blanks" => ($ᵗ (Fin N → R))

noncomputable def columnOrder : Option U ≃ Fin D := Fintype.equivOfCardEq (by
  rw [Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
  exact Nat.sub_add_cancel (by unfold size scale; exact Nat.one_le_pow _ _ (by omega)))

noncomputable def assembled (A : A0) (b : V) : CType :=
  Matrix.of fun i l ↦ Option.elim ((columnOrder k).symm l) (b i) (fun a ↦ A a i)

theorem assembled_head (A : A0) (b : V) (i : Fin N) :
    assembled k A b i (columnOrder k none) = b i := by simp [assembled]

theorem assembled_tail (A : A0) (b : V) (i : Fin N) (a : U) :
    assembled k A b i (columnOrder k (some a)) = A a i := by simp [assembled]

noncomputable def joinColumns : (A0 × (Fin N → R)) ≃ CType where
  toFun x := assembled k x.1 x.2
  invFun C := (Matrix.of fun a i ↦ C i (columnOrder k (some a)),fun i ↦ C i (columnOrder k none))
  left_inv x := by
    apply Prod.ext
    · ext a i; simp [assembled_tail]
    funext i; simp [assembled_head]
  right_inv C := by
    ext i l
    obtain ⟨a,rfl⟩ := (columnOrder k).surjective l
    cases a <;> simp [assembled_head,assembled_tail]

theorem assembled_kernel (A : A0) (b : V) (t : Secret k)
    (ht : imageOf k (assembled k A b) t = 0) :
    A *ᵥ binaryEmbed t = 0 ∧ b ⬝ᵥ binaryEmbed t = 0 := by
  constructor
  · funext a
    have h := congrFun ht (columnOrder k (some a))
    simpa only [imageOf,vecMul,mulVec,dotProduct,assembled_tail,Pi.zero_apply,
      mul_comm] using h
  have h := congrFun ht (columnOrder k none)
  simpa only [imageOf,vecMul,dotProduct,assembled_head,Pi.zero_apply,mul_comm] using h

variable (T : Finset (Fin (dimension k)))

def disclose (r b : V) : V := fun i ↦ if i ∈ T then b i else r i

noncomputable def withheld (r : V) (x : A0 × (Fin N → R)) := assembled k x.1 (disclose k T r x.2)

theorem agree_gap (r b : V) (s t : Secret k) (h : agreesOff k T s t) :
    (b - disclose k T r b) ⬝ᵥ binaryEmbed s =
      (b - disclose k T r b) ⬝ᵥ binaryEmbed t := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ T
  · simp [disclose,hi]
  simp [binaryEmbed,h i hi]

theorem short_gap (A : A0) (r : V) (z : U → R) (e : V)
    (he : ∀ i, Dual.mag (e i) ≤ narrowPrecision k) (s t : Secret k)
    (h : agreesOff k T s t)
    (ht : imageOf k (withheld k T r (A,z ᵥ* A + e)) t = 0) :
    Dual.mag (((z ᵥ* A + e) - disclose k T r (z ᵥ* A + e)) ⬝ᵥ binaryEmbed s) ≤
      N * narrowPrecision k := by
  obtain ⟨ha,hb⟩ := assembled_kernel k A (disclose k T r (z ᵥ* A + e)) t ht
  rw [agree_gap k T _ _ s t h,sub_dotProduct,hb,sub_zero,add_dotProduct,
    ← dotProduct_mulVec,ha,dotProduct_zero,zero_add]
  unfold Dual.mag dotProduct
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦ narrowPrecision k) ?_).trans ?_
  · intro i _
    cases hi : t i
    · simpa [binaryEmbed,hi] using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
        (Nat.zero_le (narrowPrecision k))
    simpa [binaryEmbed,hi,Dual.mag] using he i
  simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

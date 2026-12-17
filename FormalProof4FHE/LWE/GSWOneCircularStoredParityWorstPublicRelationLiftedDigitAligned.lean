import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCombined
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixConditional

/-! # Moving the affine part into the masks before binary compression -/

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

def residual (s : Secret k) : Body k :=
  - (stepSize • StoredParity.upper (cutoff k) (-cross k s))

def discarded (s : Secret k) : Body k := -StoredParity.low (cutoff k) (-cross k s)

theorem decompose (s : Secret k) :
    sig s = binaryEmbed s ᵥ* (Correction.Affine.genuine k).1 +
      residual k s + discarded k s := by
  have he := congrArg Prod.snd (Correction.Affine.split_signal k (s,0))
  simp only [actual,Correction.Affine.applyShift,Prod.mk_add_mk] at he
  have h : (Correction.Affine.genuine k).2 = 0 := rfl
  rw [h,add_zero] at he
  rw [he,residual,discarded,add_assoc,← neg_add,add_comm (_ • _),
    StoredParity.split,neg_neg]

theorem inactive (s : Secret k) (j : Fin M) (hj : active k j = false) :
    residual k s j = 0 := by
  simp [residual,StoredParity.upper,Correction.Affine.Digits.inactive k s j hj]

theorem no_public (s : Secret k) (i : Fin pub) :
    residual k s (publicColumn (native k) (n := N) i) = 0 :=
  inactive k s _ (Correction.Affine.Digits.public_untouched k i)

theorem discarded_small (s : Secret k) (i : Fin M) :
    (LatticeCrypto.centeredRepr (discarded k s i)).natAbs ≤ 2^cutoff k := by
  rw [discarded,Pi.neg_apply,LatticeCrypto.centeredRepr_natAbs_neg]
  exact (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans
    (Nat.mod_lt _ (by positivity)).le

def aligned (f : Guess k) : Response k := fun s ↦
  Correction.shifted k f (-(Correction.Affine.genuine k).1,residual k s)

theorem aligned_save (f : Guess k) (s : Secret k) (A : AType) (b : Body k) :
    aligned k f s (save (A,b)) =
      f (save (A - (Correction.Affine.genuine k).1,b + residual k s)) := by
  simp only [aligned,Correction.shifted,unpack,readView_storeTranscript,Prod.mk_add_mk,
    sub_eq_add_neg]

theorem aligned_small (f : Guess k) (B : Polynomial ℕ) (hf : Fits k f (B.eval k))
    (s : Secret k) : Fits k (aligned k f s) ((queryPoly B).eval k) := by
  intro i
  rw [query_eval]
  exact (translate (native k) (publicSamples k) (show modulus k = 2^width k by
    unfold modulus; rfl) (fun x ↦ f x i) (hf i) (-(Correction.Affine.genuine k).1,residual k s)).budget (Nat.le_succ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse

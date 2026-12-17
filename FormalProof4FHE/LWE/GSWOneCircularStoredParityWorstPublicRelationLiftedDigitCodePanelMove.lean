import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanelKernel

/-! # Row and body translations for decoders with a fixed output bit -/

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

def rowTape (j : Fin N) (z : Body k) : AType :=
  Matrix.of fun i a ↦ if i = j then z a else 0

theorem rowTape_dot (j : Fin N) (z : Body k) (s : Secret k) (hs : s j = true) :
    binaryEmbed s ᵥ* rowTape k j z = z := by
  funext a
  simp [rowTape,vecMul,dotProduct,mul_ite,binaryEmbed,hs]

theorem rowTape_mul (j : Fin N) (C : CType) (u : Y) (H : HType) :
    restoreRow k u j C * H = C * H + rowTape k j (u ᵥ* H) := by
  rw [restoreRow,Matrix.sub_mul,sub_eq_add_neg]
  apply congrArg (C * H + ·) (show -(adjust k (blank k) j u * H) = rowTape k j (u ᵥ* H) from ?_)
  ext i a
  by_cases h : i = j <;> simp [rowTape,adjust,blank,h,Matrix.mul_apply,vecMul,dotProduct]

def pinned (j : Fin N) (f : Guess k) : Guess k :=
  fun v i ↦ if i = j then true else f v i

def moved (j : Fin N) (f : Guess k) (z : Body k) : Guess k :=
  Correction.shifted k f (rowTape k j z,z)

def Pinned (j : Fin N) (f : Guess k) : Prop := ∀ v, f v j = true

theorem pin_ok (j : Fin N) (f : Guess k) : Pinned k j (pinned k j f) := by
  intro v
  simp [pinned]

theorem move_ok (j : Fin N) (f : Guess k) (hf : Pinned k j f) (z : Body k) :
    Pinned k j (moved k j f z) := fun _ ↦ hf _

theorem pin_fits (j : Fin N) (f : Guess k) (b : ℕ) (hf : Fits k f b) :
    Fits k (pinned k j f) b := by
  intro i
  by_cases h : i = j
  · simp only [pinned,h,ite_true]
    exact (Builds.constant _ true).budget (Nat.zero_le _)
  simp only [pinned,h,ite_false]
  exact hf i

theorem move_fits (j : Fin N) (f : Guess k) (z : Body k) (P : Polynomial ℕ)
    (hf : Fits k f (P.eval k)) : Fits k (moved k j f z) ((queryPoly P).eval k) := by
  intro i
  rw [query_eval]
  exact (Correction.translate (native k) pub (show modulus k = 2^W by unfold modulus; rfl)
    (fun x ↦ f x i) (hf i) (rowTape k j z,z)).budget (Nat.le_succ _)

theorem move_rate (j : Fin N) (f : Guess k) (hf : Pinned k j f) (z : Body k) :
    linearRate k (putSignal k (moved k j f z)) = linearRate k (putSignal k f) := by
  rw [linearRate,linearRate]
  apply mean_perm (Equiv.addRight (rowTape k j z))
  intro A
  apply congrArg (expectation secrets)
  funext s
  apply congrArg (expectation err)
  funext e
  rw [put_save,put_save]
  by_cases h : s j = true
  · simp only [moved,Correction.shifted,unpack,readView_storeTranscript,
      Prod.mk_add_mk,Equiv.coe_addRight,vecMul_add,rowTape_dot k j z s h]
    rw [add_right_comm _ z e,add_right_comm _ z (sig s)]
  have hn (v) : f v ≠ s := fun he ↦ h ((congrFun he j).symm.trans (hf v))
  simp only [moved,Correction.shifted,hn,ite_false]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

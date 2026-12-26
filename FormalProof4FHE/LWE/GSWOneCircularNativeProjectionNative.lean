import FormalProof4FHE.LWE.GSWOneCircularNativeProjectionRead

/-! # The exact GSW stamp from fixed coefficients on the transposed mask -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeProjection
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)
open NativeExtend (medium)
open NativeTranspose (times transposed exchange)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeCoupled (index unwrap mirror response layout unfoldMask form joint)
open NativeTranspose (gadget point signed gadget_mul)
open Sketch (accept)

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "Col" => Fin (count k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "Box" => NativeTranspose.Interior k
local notation "Mask" => Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (modulus k))
local notation "Trial" => NativeCoupled.Test k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D

/-- The public translation on the transposed interior. -/
def E : Box := fun i ↦ Matrix.of fun j c ↦ gadget k c (some i) (some j)

/-- The remaining linear term in the response. -/
def H : Mask := Matrix.of fun i c ↦ -gadget k c none (some i)

theorem first_zero (c : Col) (i : Option (Fin (dimension k))) : gadget k c i none = 0 := by
  cases ha : NativePad.field k c with
  | none => simp [gadget,ha]
  | some a =>
    obtain ⟨j,v,l⟩ := a
    simp [gadget,ha]

theorem exact_stamp (s : Ks) : message (E k) (H k) s = mark s := by
  apply Prod.ext
  · ext i c
    have h := congrFun (gadget_mul k s c) (some i)
    simpa only [message,E,NativeTranspose.times,vecMul,mulVec,dotProduct,Matrix.of_apply,
      Fintype.sum_option,first_zero,zero_mul,zero_add,point,signed,Option.elim_some,mul_comm] using! h
  funext c
  have h := congrFun (gadget_mul k s c) none
  simp only [mulVec,dotProduct,Fintype.sum_option,first_zero,zero_mul,zero_add,point,
    signed,Option.elim_some,Option.elim_none,mul_comm] at h
  simp only [message,H,vecMul,dotProduct,Matrix.of_apply,mul_neg,Finset.sum_neg_distrib]
  rw [h,neg_neg]

def displacement (i : ℕ) := bound (dimension i) (GSWOneCircular.weight i)

theorem small_error (hk : 2 ≤ k) : radius k ≤ GSWOneCircular.weight k := by
  unfold radius GSWOneCircular.weight
  apply Nat.pow_le_pow_right (by decide)
  have hh : 3 * scale k ≤ scale k ^ 2 := by unfold scale; nlinarith
  omega

noncomputable def loss (i : ℕ) :=
  Reduction.loss (count i) (wideRadius i) (retries i) (displacement i)

theorem loss_small : negligible (fun i ↦ ENNReal.ofReal (loss i)) := by
  refine Mask.Transport.Flood.loss_negligible displacement ((size+1)*2) ?_
  intro i
  rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_ofNat,size_eq]
  have he : displacement i = (dimension i+1)*2*GSWOneCircular.weight i := by
    unfold displacement bound
    ring
  rw [he]
  exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_add_left _ _)

def test (D : offer) : Trial := trial (fresh k) (H k) (rawTest D)

theorem uniform_eq (D : offer) :
    NativeCoupled.uniform (E k) (test k D) = score idealView D := by
  rw [test,fair,NativePublic.ideal_eq]

theorem close (hk : 2 ≤ k) (D : offer) :
    |NativeCoupled.common k (E k) (test k D) - score realView D| ≤ loss k := by
  rw [NativeCoupled.common,NativePublic.real_eq]
  refine uniform_average _ _ fun s ↦ ?_
  have he := comparison (wideRadius k) (retries k) (E k) (H k) s (medium k)
    (b := GSWOneCircular.weight k)
    (fun x hx ↦ (NativeExtend.medium_bound k x hx).trans (small_error k hk)) (rawTest D)
  rw [exact_stamp] at he
  exact he

noncomputable def gap (D : offer) :=
  |NativeCoupled.common k (E k) (test k D) - NativeCoupled.uniform (E k) (test k D)|

theorem compare (hk : 2 ≤ k) (D : offer) :
    |gap k D - (|score realView D - score idealView D|)| ≤ loss k := by
  rw [gap,uniform_eq]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact close k hk D

end FormalProof4FHE.LWE.GSWOneCircular.NativeProjection

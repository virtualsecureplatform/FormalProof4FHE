import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMiniIndex

/-! # Embedding a smaller binary secret in the public rows -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini

variable {l m : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "SmallT" => (Fin (dimension l) → T) × T


def cut (h : LayoutFit k l m) : R →+* Z :=
  ZMod.castHom (by
    rw [show D = 2^w by rfl,show modulus l = 2^width l by unfold modulus width; rfl]
    exact pow_dvd_pow 2 h.bits) Z

def liftBits (_h : LayoutFit k l m) (s : Secret l) : Secret k :=
  fun i ↦ if p : i.val < n then s ⟨i.val,p⟩ else false

theorem lift_at (h : LayoutFit k l m) (s : Secret l) (i : Fin n) :
    liftBits k h s (Fin.castLE h.cols i) = s i := by
  unfold liftBits
  rw [dite_eq_left (show (Fin.castLE h.cols i).val < n from i.isLt)]
  rfl

theorem lift_dot {α : Type} [CommRing α] (h : LayoutFit k l m) (s : Secret l) (a : Fin N → α) :
    dotProduct (binaryEmbed s) (fun i ↦ a (Fin.castLE h.cols i)) =
      dotProduct (binaryEmbed (liftBits k h s)) a := by
  refine Fintype.sum_of_injective (Fin.castLEEmb h.cols) (Fin.castLEEmb h.cols).injective
    _ _ ?_ ?_
  · intro j hj
    have hn : ¬j.val < n := fun ht ↦ hj ⟨⟨j.val,ht⟩,rfl⟩
    simp only [binaryEmbed,liftBits,dite_eq_right hn]
    simp
  intro i
  simp [binaryEmbed,lift_at]

def masks (h : LayoutFit k l m) (C : Tbl) (A : Matrix (Fin n) (Fin m) R) : Tbl :=
  fun j i ↦ if p : i.val < n then cut k h (A ⟨i.val,p⟩ (Fin.castLE h.rows j)) else C j i

def publicView (h : LayoutFit k l m) (C : Tbl) (X : BatchTranscript R n m) : pub :=
  (Recycle.rows (masks k h C X.1),fun j ↦ cut k h (X.2 (Fin.castLE h.rows j)))

theorem public_real (h : LayoutFit k l m) (C : Tbl) (s : Secret l) (A : Matrix (Fin n) (Fin m) R)
    (e : Fin m → R) :
    publicView k h C (A,binaryEmbed s ᵥ* A + e) =
      Recycle.encode (binaryEmbed (liftBits k h s)) (masks k h C A)
        (fun j ↦ cut k h (e (Fin.castLE h.rows j))) := by
  refine Prod.ext rfl ?_
  funext j
  change cut k h ((binaryEmbed s ᵥ* A) (Fin.castLE h.rows j) + e (Fin.castLE h.rows j)) =
    dotProduct (binaryEmbed (liftBits k h s)) (masks k h C A j) + _
  rw [map_add,← lift_dot]
  congr 1
  simp only [vecMul,dotProduct,map_sum,map_mul,binaryEmbed]
  apply Finset.sum_congr rfl
  intro i _
  simp only [masks,dite_eq_left (show (Fin.castLE h.cols i).val < n from i.isLt)]
  cases hs : s i <;> simp

theorem public_noise (h : LayoutFit k l m) (x : R) (hx : x ∈ support (narrow l)) :
    (mag (cut k h x)).natAbs ≤ narrowPrecision l := by
  have he : ((mag x : ℤ) : Z) = cut k h x := by
    rw [← map_intCast (cut k h),LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.coe_valMinAbs]
  rw [← he]
  exact (centeredRepr_intCast_natAbs_le _).trans (narrow_support_bound l x hx)

end Mini

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

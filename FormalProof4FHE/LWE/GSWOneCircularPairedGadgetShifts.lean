import FormalProof4FHE.LWE.GSWOneCircularPairedGadgetPhase

/-! # Moving gadget terms between mask positions -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedGadget

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Small width)
open StoredParity.Circuit
open NativeCoupled (mirror layout unwrap unfoldMask response sample common independent)
open NativeTranspose (times transposed exchange)
open NativeExtend (medium)
open Sketch (accept)
open Extrapolate (score)

open NativeLinearHint (test offset coeffs)
open PairedCompression (Covers translated correction)
open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)

/-! ## Dense mask shifts with a common linear projection -/

section

variable (k : ℕ)
local notation "Q" => ZMod (modulus k)
local notation "K" => Bits (dimension k)
local notation "Pos" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Box" => NativeTranspose.Interior k
local notation "offer" => ViewObserver k

/-- Change the linear representative without changing any quadratic phase. -/
def reroute (P H : Box) : Box := fun i ↦ P i - H i + PairedCompression.flip H i

theorem transposed_eq (P H : Box) (s : K) :
    transposed (reroute k P H) s = transposed P s - transposed H s + times H s := by
  ext j c
  simp [reroute,transposed,times,PairedCompression.flip,vecMul,dotProduct,
    mul_add,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem represents (P H : Box) {J : Mask} (hp : Represents k P J) :
    Represents k (reroute k P H) J := by
  intro s
  rw [← exchange,transposed_eq,vecMul_add,vecMul_sub,exchange,exchange,sub_add_cancel,hp s]

variable {r : ℕ}
local notation "Y" => Matrix (Fin (dimension k)) (Fin r) (ZMod (modulus k))
local notation "D" => Fin (dimension k) → Matrix (Fin r) (Fin (count k)) (ZMod (modulus k))

def projected (U : Y) (V : D) : Box := fun j ↦ U * V j

theorem depends (U : Y) (V : D) (s t : K)
    (h : binaryEmbed s ᵥ* U = binaryEmbed t ᵥ* U) :
    times (projected k U V) s = times (projected k U V) t := by
  ext j c
  simp only [times,of_apply,projected,← vecMul_vecMul,h]

theorem fits_label (hr : 2*r ≤ (k+1)^3) :
    Fintype.card (Fin r → Q) ≤ PairedCompression.allowance k := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,PairedCompression.allowance]
  unfold modulus
  change (2^((k+1)^2))^r ≤ 2^((k+1)^5/2)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.le_div_iff_mul_le (by decide)]
  calc
    _ = (k+1)^2 * (2*r) := by ring
    _ ≤ (k+1)^2 * (k+1)^3 := Nat.mul_le_mul_left _ hr
    _ = _ := by ring

/-- A single shift can change many positions in the mask at once.
The test may use all other information, including the whole body. -/
def Invariant (P H : Box) (d : offer) : Prop :=
  ∀ (s : K) (A : Mask) (b : Body),
    afterNoise k d (A + (transposed P s - transposed H s)) b = afterNoise k d A b

theorem short_of_invariant (P : Box) (U : Y) (V : D) (d : offer)
    (hr : 2*r ≤ (k+1)^3) (h : Invariant k P (projected k U V) d) :
    Short k (reroute k P (projected k U V)) d := by
  refine ⟨Fin r → Q,inferInstance,fun s ↦ binaryEmbed s ᵥ* U,fits_label k hr,?_⟩
  intro s t he
  funext A b
  have hx (x : K) : displaced k (reroute k P (projected k U V)) d x A b =
      afterNoise k d (A + times (projected k U V) x) b := by
    rw [displaced,transposed_eq,add_comm (_ - _),← add_assoc,h]
  rw [hx,hx,depends k U V s t he]

def diagonal (P : Box) : Mask := Matrix.of fun i c ↦ P i i c

def strip (P : Box) : Box := fun i ↦ Matrix.of fun j c ↦
  if i = j then 0 else P i j c

theorem strip_apply (P : Box) (s : K) (i : Pos) (c : Col) :
    transposed (strip k P) s i c =
      transposed P s i c - binaryEmbed s i * P i i c := by
  have h (j : Pos) : strip k P j i c = P j i c - (if j = i then P j i c else 0) := by
    by_cases he : j = i <;> simp [strip,he]
  simp only [transposed,of_apply,h,mul_sub,Finset.sum_sub_distrib]
  simp

theorem strip_phase (P : Box) (s : K) :
    binaryEmbed s ᵥ* times (strip k P) s =
      binaryEmbed s ᵥ* times P s - binaryEmbed s ᵥ* diagonal k P := by
  rw [← exchange,← exchange P]
  funext c
  simp only [vecMul,dotProduct,Pi.sub_apply,strip_apply,mul_sub,
    Finset.sum_sub_distrib,diagonal,of_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by cases hj : s j <;> simp [binaryEmbed,hj]

theorem strip_represents (P : Box) (J : Mask) (hp : Represents k P J) :
    Represents k (strip k P) (J - diagonal k P) := by
  intro s
  rw [strip_phase,vecMul_sub,← hp s]
  abel

end

/-! ## An independent choice of endpoint at each original GSW level -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "Q" => ZMod (modulus k)
local notation "K" => Bits (dimension k)
local notation "Pos" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "Box" => NativeTranspose.Interior k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open NativePad (field mark)
local notation "lvl" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "pubCol" => publicColumn (native k) (n := N) (p := pub)
local notation "Switch" => Fin (count k) → Bool

/-- Choose the endpoint receiving the shift separately at each gadget level. -/
def orient (a : Switch) : Box := fun i ↦ Matrix.of fun j c ↦
  if a c then offset k j i c else offset k i j c

theorem orientation (a : Switch) : Represents k (orient k a) (coeffs k none) := by
  intro s
  apply congrArg (fun b ↦ b - binaryEmbed s ᵥ* coeffs k none)
  funext c
  by_cases ha : a c
  · rw [← exchange (orient k a)]
    simp only [transposed,times,vecMul,dotProduct,orient,of_apply,ha,ite_true]
  simp only [times,vecMul,dotProduct,orient,of_apply,ha,Bool.false_eq_true,ite_false]

theorem public_eq (a : Switch) (s : K) (x : Pos) (c : Fin pub) :
    transposed (orient k a) s x (pubCol c) = 0 := by
  simp [transposed,orient,offset,coeffs,mark,NativePad.field_public]

theorem direct_eq (a : Switch) (s : K) (x i : Pos) (l : lvl) :
    transposed (orient k a) s x (levelRow k (i,0) l) = 0 := by
  suffices ∀ c : Col, field k c = some (i,0,l) → transposed (orient k a) s x c = 0 from
    this _ (NativePad.field_level k i 0 l)
  intro c hc
  simp [transposed,orient,offset,coeffs,mark,hc]

theorem product_eq (a : Switch) (s : K) (x i j : Pos) (l : lvl) :
    transposed (orient k a) s x (levelRow k (i,j.succ) l) =
      if a (levelRow k (i,j.succ) l) then
        if x = j then binaryEmbed s i * (2:Q)^l.val else 0
      else if x = i then binaryEmbed s j * (2:Q)^l.val else 0 := by
  suffices ∀ c : Col, field k c = some (i,j.succ,l) →
      transposed (orient k a) s x c =
      if a c then (if x = j then binaryEmbed s i * (2:Q)^l.val else 0)
      else if x = i then binaryEmbed s j * (2:Q)^l.val else 0 from
    this _ (NativePad.field_level k i j.succ l)
  intro c hc
  by_cases ha : a c
  · by_cases hx : x = j <;> simp [transposed,orient,offset,coeffs,mark,hc,
      ha,hx,eq_comm (a := j) (b := x)]
  by_cases hx : x = i <;> simp [transposed,orient,offset,coeffs,mark,hc,ha,hx]

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedGadget

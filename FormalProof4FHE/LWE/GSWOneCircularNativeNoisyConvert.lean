import FormalProof4FHE.LWE.GSWOneCircularNativeNoisyScale

/-! # Converting the auxiliary marks while keeping the masks uniform -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeNoisy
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

open NativePad (field field_level mark markBatch mark_stamp message atLevel
  encode freshAt fresh_eq plain avg_prod)
open LeftoverHash (binarySubsetSum)
open NativeBias (iid_average uniform_average)
open TFHE.NoiseBounds

/-! ## Correcting high gadget levels by an invertible shear -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Mask" => PlantedMasks.Mask k
local notation "pub" => publicSamples k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Q" => ZMod (modulus k)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "coord" => Fin (N+1)
local notation "shape" => Fin N → Fin Wg → Q
local notation "a" => depth k
local notation "m" => length k
local notation "Kp" => Bits (length k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)

def helper (j : coord) (r : Fin m) : Fin M :=
  let u : Fin N × Fin a := finProdFinEquiv.symm r
  levelRow k (u.1,j) (u.2.castLE (min_le_left _ _))

def low (c : Fin M) : Bool := match field k c with
  | none => false
  | some (_,_,l) => decide (l.val < a)

theorem low_helper (j : coord) (r : Fin m) : low k (helper k j r) = true := by
  simp only [helper,low,field_level,decide_eq_true_eq]
  exact (finProdFinEquiv.symm r : Fin N × Fin a).2.isLt

def masked (t : Kp) : shape := fun i l ↦
  if hl : l.val < a then lift k (binaryEmbed t (finProdFinEquiv (i,(⟨l.val,hl⟩ : Fin a)))) else 0

theorem masked_helper (t : Kp) (r : Fin m) (j : coord) (u : Option (Fin N)) :
    mark k (masked k t) u (helper k j r) =
      if Fin.cases none some j = u then lift k (binaryEmbed t r) else 0 := by
  let v : Fin N × Fin a := finProdFinEquiv.symm r
  change mark k (masked k t) u (levelRow k (v.1,j) (v.2.castLE (min_le_left _ _))) = _
  simp only [mark,field_level]
  have hh : (v.2.castLE (show a ≤ Wg from min_le_left _ _)).val < a := v.2.isLt
  have hx : masked k t v.1 (v.2.castLE (min_le_left _ _)) = lift k (binaryEmbed t r) := by
    unfold masked
    split
    · change lift k (binaryEmbed t (finProdFinEquiv v)) = _
      rw [show finProdFinEquiv v = r from Equiv.apply_symm_apply _ _]
    · contradiction
  rw [hx]

/-- Only the helper columns feed the high levels. -/
def cross (C : Cmat) (x : Body) (c : Fin M) : Q :=
  match field k c with
  | none => 0
  | some (i,j,l) => if l.val < a then 0 else
      ∑ r, (coeff k C i l r:Q) * x (helper k j r)

theorem cross_low (C : Cmat) (x : Body) {c : Fin M} (hl : low k c = true) :
    cross k C x c = 0 := by
  unfold cross
  unfold low at hl
  cases h : field k c with
  | none => rfl
  | some p =>
    obtain ⟨i,j,l⟩ := p
    simp only [h,decide_eq_true_eq] at hl
    simp only [ite_eq_left hl]

theorem cross_add (C : Cmat) (x y : Body) :
    cross k C (x+y) = cross k C x + cross k C y := by
  funext c
  rw [Pi.add_apply]
  unfold cross
  cases h : field k c with
  | none => simp
  | some p =>
    obtain ⟨i,j,l⟩ := p
    by_cases hl : l.val < a <;> simp [hl,mul_add,Finset.sum_add_distrib]

theorem cross_twice (C : Cmat) (x : Body) :
    cross k C (cross k C x) = 0 := by
  funext c
  rw [cross]
  cases h : field k c with
  | none => rfl
  | some p =>
    obtain ⟨i,j,l⟩ := p
    simp only [cross_low k C x (low_helper k _ _),mul_zero,Finset.sum_const_zero,ite_self]
    rfl

def transform (C : Cmat) : (Body) →ₗ[Q] (Body) where
  toFun x := x - cross k C x
  map_add' x y := by rw [cross_add]; abel
  map_smul' z x := by
    have hc : cross k C (z • x) = z • cross k C x := by
      funext c
      rw [Pi.smul_apply]
      unfold cross
      cases h : field k c with
      | none => simp
      | some p =>
        obtain ⟨i,j,l⟩ := p
        by_cases hl : l.val < a
        · simp [hl]
        simp only [ite_eq_right hl,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ mul_left_comm _ _ _
    rw [hc,smul_sub,RingHom.id_apply]

def shear (C : Cmat) : Mask ≃ Mask where
  toFun A := Matrix.of fun i ↦ A i - cross k C (A i)
  invFun A := Matrix.of fun i ↦ A i + cross k C (A i)
  left_inv A := by
    have he (x : Body) : cross k C (x-cross k C x) = cross k C x := by
      have h := cross_add k C (x-cross k C x) (cross k C x)
      rw [sub_add_cancel,cross_twice,add_zero] at h
      exact h.symm
    ext i c
    change (A i - cross k C (A i) + cross k C (A i - cross k C (A i))) c = _
    rw [he,sub_add_cancel]
  right_inv A := by
    ext i c
    change (A i + cross k C (A i) - cross k C (A i + cross k C (A i))) c = _
    rw [cross_add,cross_twice,add_zero,add_sub_cancel_right]

theorem shear_mul (C : Cmat) (A : Mask) (s : Ks) :
    transform k C (binaryEmbed s ᵥ* A) = binaryEmbed s ᵥ* (shear k C A) := by
  rw [vecMul_eq_sum,vecMul_eq_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _

def onBatch (C : Cmat) (X : Obs) : Obs :=
  (shear k C X.1,transform k C X.2)

theorem onBatch_add (C : Cmat) (X Y : Obs) :
    onBatch k C (X + Y) = onBatch k C X + onBatch k C Y := by
  refine Prod.ext ?_ (map_add _ _ _)
  ext i c
  exact congrFun (map_add (transform k C) (X.1 i) (Y.1 i)) c

/-- The shear fixes every public column. -/
theorem public_fixed (C : Cmat) (x : Body) (i : Fin pub) :
    transform k C x (publicColumn (native k) (n := N) (p := pub) i) =
      x (publicColumn (native k) (n := N) (p := pub) i) := by
  simp [transform,cross,NativePad.field_public]

end

/-! ## Removing the auxiliary bits without resampling the low columns -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Q" => ZMod (modulus k)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "shape" => Fin N → Fin Wg → Q
local notation "target" => stamp (native k) (publicSamples k)
local notation "R" => ZMod (base k)
local notation "a" => depth k
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)

def shown (h : V) : shape := fun i l ↦
  if l.val < a then 0 else lift k ((atLevel k l:R) * h i)

/-- The marks on helper columns are small enough to include in the
flooding error, even if all auxiliary bits equal one. -/
def imprint (t : Kp) (y : V) : shape := fun i l ↦
  if l.val < a then masked k t i l else lift k ((atLevel k l:R) * y i)

theorem remove (hk : 6 ≤ k) (C : Cmat) (t : Kp) (y : V) (j : Option (Fin N)) :
    transform k C (mark k (masked k t) j) +
      mark k (shown k (binarySubsetSum C t + y)) j = mark k (imprint k t y) j := by
  funext c
  simp only [transform,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.sub_apply,cross]
  cases hc : field k c with
  | none => simp [mark,hc]
  | some p =>
    obtain ⟨i,v,l⟩ := p
    by_cases hj : Fin.cases none some v = j
    · by_cases hl : l.val < a
      · simp [mark,hc,hj,shown,imprint,hl]
      simp only [masked_helper,ite_eq_left hj]
      simp only [mark,hc,ite_eq_left hj,masked,dite_eq_right hl,shown,imprint,ite_eq_right hl,
        cancel k hk]
      abel
    simp only [masked_helper,ite_eq_right hj,mul_zero,Finset.sum_const_zero]
    simp [mark,hc,hj]

theorem batch_cancel (hk : 6 ≤ k) (C : Cmat) (t : Kp) (y : V) :
    onBatch k C (markBatch k (masked k t)) +
      markBatch k (shown k (binarySubsetSum C t + y)) = markBatch k (imprint k t y) := by
  refine Prod.ext ?_ (remove k hk C t y none)
  ext i c
  exact congrFun (remove k hk C t y (some i)) c

def missing (t : Kp) (x : Ks) (η : V) : Obs :=
  target x - markBatch k (imprint k t (offset k x η))

def error (C : Cmat) (t : Kp) (s x : Ks) (η : V) (e : Body) : Body :=
  transform k C e + binaryEmbed s ᵥ* (missing k t x η).1 - (missing k t x η).2

def input (s : Ks) (t : Kp) (A : Mask) (e : Body) : Obs :=
  encode k s A e + markBatch k (masked k t)

/-- All inputs to this transformation are public, apart from fresh
independent coins f. Neither secret nor the hint error is used. -/
def convert (C : Cmat) (h : V) (f : Body) (B : Obs) : Obs :=
  onBatch k C B + markBatch k (shown k h) + (0,f)

def outputMask (C : Cmat) (t : Kp) (x : Ks) (η : V) : Mask ≃ Mask :=
  (shear k C).trans (Equiv.subRight (missing k t x η).1)

theorem converted (hk : 6 ≤ k) (C : Cmat) (t : Kp) (s x : Ks) (η : V) (A : Mask)
    (e f : Body) :
    convert k C (hint k C t x η) f (input k s t A e) =
      encode k s (outputMask k C t x η A) (error k C t s x η e + f) + target x := by
  rw [convert,input,hint,onBatch_add,add_assoc _ (onBatch k C (markBatch k (masked k t))),
    batch_cancel k hk]
  have hm : outputMask k C t x η A = shear k C A - (missing k t x η).1 := rfl
  apply Prod.ext
  · simp only [Prod.fst_add,encode,onBatch,hm,
      missing,Prod.fst_sub]
    abel
  simp only [Prod.snd_add,encode,onBatch,hm,
    error,missing,Prod.fst_sub,Prod.snd_sub,map_add,shear_mul,vecMul_sub]
  abel

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeNoisy

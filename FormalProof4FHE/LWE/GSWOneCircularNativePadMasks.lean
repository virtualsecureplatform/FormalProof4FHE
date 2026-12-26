import FormalProof4FHE.LWE.GSWOneCircularNativePadLayout

/-! # Converting the hint while preserving uniform masks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePad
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

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Q" => ZMod (modulus k)
local notation "D" => base k
local notation "a" => depth k
local notation "Kp" => Bits (length k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)

/-- Only the helper columns feed the high levels. -/
def cross (C : Cmat) (x : Body) (c : Fin M) : Q :=
  match field k c with
  | none => 0
  | some (i,j,l) => if l.val < a then 0 else
      ∑ r, (coeff k C i l r:Q) * x (helper k j r)

def stretch (x : Body) (c : Fin M) : Q := if low k c then (D:Q) * x c else x c

def row (C : Cmat) (x : Body) : Body := stretch k x - cross k C x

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
  toFun := row k C
  map_add' x y := by
    have he : stretch k (x+y) = stretch k x + stretch k y := by
      funext c
      cases hl : low k c <;> simp [stretch,hl,mul_add]
    rw [row,row,row,he,cross_add]
    abel
  map_smul' z x := by
    change row k C (z • x) = z • row k C x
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
    have ht : stretch k (z • x) = z • stretch k x := by
      funext c
      cases hl : low k c <;> simp [stretch,hl,mul_left_comm]
    rw [row,row,hc,ht,smul_sub]

theorem remove (hk : 1 ≤ k) (C : Cmat) (t : Kp) (s : Ks) (u : Option (Fin N)) :
    transform k C (mark k (masked k t) u) + mark k (disclosed k (hint k C t s)) u =
      mark k (disclosed k (binaryEmbed s)) u := by
  funext c
  simp only [transform,LinearMap.coe_mk,AddHom.coe_mk,row,Pi.add_apply,Pi.sub_apply,stretch,cross]
  cases hc : field k c with
  | none => simp [mark,hc,low]
  | some p =>
    obtain ⟨i,j,l⟩ := p
    by_cases hu : Fin.cases none some j = u
    · by_cases hl : l.val < a
      · simp [mark,hc,hu,masked,disclosed,low,hl,annihilate k hk]
      simp only [masked_helper,ite_eq_left hu]
      simp [mark,hc,hu,masked,disclosed,low,hl,cancel k hk]
    simp only [masked_helper,ite_eq_right hu,mul_zero,Finset.sum_const_zero]
    simp [mark,hc,hu]

end

/-! ## Uniformity after replacing the low digit -/

section

variable (k : ℕ)
local notation "Mask" => PlantedMasks.Mask k
local notation "Q" => ZMod (modulus k)
local notation "q" => modulus k
local notation "b" => GSWOneCircular.weight k
local notation "D" => base k
local notation "R" => ZMod (base k)
local notation "a" => depth k
local notation "Low" => Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (base k))

/-- Complete a multiple of the small modulus with a random low digit.
The unused quotient makes the map a permutation. -/
def digit (x : Q) (y : R) : Q × R :=
  ((D:Q)*x+(y.val:Q),↑(x.val/b))

def undoDigit (z : Q) (w : R) : Q × R :=
  (↑(z.val / D + b*w.val),↑z.val)

theorem digit_right (hk : 1 ≤ k) (z : Q) (w : R) :
    digit k (undoDigit k z w).1 (undoDigit k z w).2 = (z,w) := by
  have hl : z.val / D < b := (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr
    (z.val_lt.trans_eq (factor k hk).symm)
  have hb : z.val / D + b*w.val < q := by
    refine lt_of_lt_of_eq ?_ (factor k hk)
    exact (Nat.add_lt_add_right hl _).trans_le (by
      rw [add_comm,← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ w.val_lt)
  apply Prod.ext
  · simp only [digit,undoDigit,Nat.cast_add,Nat.cast_mul,ZMod.val_natCast,mul_add]
    rw [← mul_assoc, mul_comm (D:Q) (b:Q),← Nat.cast_mul b D,factor k hk,
      ZMod.natCast_self,zero_mul,add_zero,add_comm,← Nat.cast_mul,← Nat.cast_add,
      Nat.mod_add_div,ZMod.natCast_zmod_val]
  simp only [digit,undoDigit,ZMod.val_natCast,Nat.mod_eq_of_lt hb,
    Nat.add_mul_div_left _ _ (show 0 < b by unfold GSWOneCircular.weight; positivity),
    Nat.div_eq_of_lt hl,zero_add,
    ZMod.natCast_zmod_val]

def fill (L : Low) : Mask :=
  Matrix.of fun i c ↦ if low k c then ((L i c).val:Q) else 0

def scaled (A : Mask) (L : Low) : Mask := Matrix.of (fun i ↦ stretch k (A i)) + fill k L

def keep (A : Mask) (L : Low) : Low :=
  Matrix.of fun i c ↦ if low k c then (digit k (A i c) (L i c)).2 else L i c

theorem permute (hk : 1 ≤ k) : Function.Bijective (fun p : Mask × Low ↦
    (scaled k p.1 p.2, keep k p.1 p.2)) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,rfl⟩
  rintro ⟨A,L⟩
  let X := Matrix.of fun i c ↦ if low k c then (undoDigit k (A i c) (L i c)).1 else A i c
  let Y := Matrix.of fun i c ↦ if low k c then (undoDigit k (A i c) (L i c)).2 else L i c
  refine ⟨(X,Y),Prod.ext ?_ ?_⟩
  · ext i c
    have h := congrArg Prod.fst (digit_right k hk (A i c) (L i c))
    cases ht : low k c
    · simp [scaled,fill,stretch,X,ht]
    simpa only [scaled,fill,of_apply,Matrix.add_apply,stretch,ht,ite_true,X,Y,digit] using h
  ext i c
  have h := congrArg Prod.snd (digit_right k hk (A i c) (L i c))
  cases ht : low k c
  · simp [keep,Y,ht]
  simpa only [keep,of_apply,ht,ite_true,X,Y] using h

theorem scaled_uniform (hk : 1 ≤ k) (F : Mask → ℝ) :
    (𝔼 A, 𝔼 L, F (scaled k A L)) = 𝔼 A, F A := by
  have h := Fintype.expect_equiv (Equiv.ofBijective _ (permute k hk))
    (fun p ↦ F (scaled k p.1 p.2)) (fun p ↦ F p.1) (fun _ ↦ rfl)
  simpa only [← Finset.univ_product_univ,Finset.expect_product,
    Finset.expect_const Finset.univ_nonempty] using h

end

/-! ## The converted masks are exactly uniform -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Kp" => Bits (length k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Low" => Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (base k))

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

def onMasks (C : Cmat) (A : Mask) : Mask :=
  Matrix.of fun i ↦ transform k C (A i)

theorem onMasks_eq (C : Cmat) (A : Mask) (L : Low) :
    onMasks k C A + fill k L = scaled k (shear k C A) L := by
  refine congrArg (· + fill k L) ?_
  ext i c
  change stretch k (A i) c - cross k C (A i) c = stretch k (A i - cross k C (A i)) c
  cases h : low k c
  · simp [stretch,h]
  simp [stretch,h,cross_low k C (A i) h]

theorem masks (hk : 1 ≤ k) (C : Cmat) (z : Mask) (F : Mask → ℝ) :
    (𝔼 A, 𝔼 L, F (onMasks k C A + fill k L + z)) = 𝔼 A, F A := by
  simp only [onMasks_eq]
  rw [Fintype.expect_equiv (shear k C) _ (fun X ↦ 𝔼 L, F (scaled k X L + z)) (fun _ ↦ rfl)]
  rw [scaled_uniform k hk (fun A ↦ F (A+z))]
  exact Fintype.expect_equiv (Equiv.addRight z) _ F fun _ ↦ rfl

theorem onMasks_mul (C : Cmat) (A : Mask) (s : Ks) :
    transform k C (binaryEmbed s ᵥ* A) = binaryEmbed s ᵥ* onMasks k C A := by
  rw [vecMul_eq_sum,vecMul_eq_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _

def onBatch (C : Cmat) (X : Obs) : Obs :=
  (onMasks k C X.1,transform k C X.2)

theorem onBatch_add (C : Cmat) (X Y : Obs) :
    onBatch k C (X + Y) = onBatch k C X + onBatch k C Y := by
  refine Prod.ext ?_ (map_add _ _ _)
  ext i c
  exact congrFun (map_add (transform k C) (X.1 i) (Y.1 i)) c

theorem batch_cancel (hk : 1 ≤ k) (C : Cmat) (t : Kp) (s : Ks) :
    onBatch k C (markBatch k (masked k t)) + markBatch k (disclosed k (hint k C t s)) =
      markBatch k (disclosed k (binaryEmbed s)) := by
  refine Prod.ext ?_ (remove k hk C t s none)
  ext i c
  exact congrFun (remove k hk C t s (some i)) c

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePad

import FormalProof4FHE.LWE.GSWOneCircularNativePadMasks

/-! # Exact conversion and its noise bound -/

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
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Q" => ZMod (modulus k)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "b" => GSWOneCircular.weight k
local notation "lvl" => Fin Wg
local notation "D" => base k
local notation "a" => depth k
local notation "m" => length k
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Low" => Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (base k))

open TFHE.NoiseBounds
local notation "mag" => LatticeCrypto.centeredRepr

def missing (s : Ks) : Obs :=
  stamp (native k) pub s - markBatch k (disclosed k (binaryEmbed s))

theorem cast_zero : (mag (0:Q)).natAbs = 0 := by
  simp [LatticeCrypto.centeredRepr_eq_valMinAbs]

theorem error_word (hk : 4 ≤ k) (s : Ks) (i : Fin N) (l : lvl) :
    (mag (message k s i l - disclosed k (binaryEmbed s) i l)).natAbs ≤ b := by
  by_cases h : s i = true
  · by_cases hl : l.val < a
    · simp only [message,binaryEmbed,h,ite_true,one_mul,disclosed,ite_eq_left hl,sub_zero]
      rw [show (2:Q)^l.val = ↑((2:ℕ)^l.val) by simp]
      refine (centeredRepr_natCast_natAbs_le _).trans ?_
      exact (Nat.pow_le_pow_right (by decide) hl.le).trans (big k hk).2
    simp only [message,binaryEmbed,h,ite_true,one_mul,disclosed,ite_eq_right hl,mul_one,
      lift_nat k (by omega),atLevel]
    have he : (2:Q)^l.val - (b:Q) * ↑(2^l.val / b : ℕ) = ↑(2^l.val % b : ℕ) := by
      rw [sub_eq_iff_eq_add,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,Nat.cast_pow,
        Nat.cast_ofNat]
    rw [he]
    exact (centeredRepr_natCast_natAbs_le _).trans
      (Nat.mod_lt _ (show 0 < b by unfold GSWOneCircular.weight; positivity)).le
  simp [message,binaryEmbed,h,disclosed,lift,cast_zero]

theorem error_mark (hk : 4 ≤ k) (s : Ks) (u : Option (Fin N)) (c : Fin M) :
    (mag (mark k (message k s) u c -
      mark k (disclosed k (binaryEmbed s)) u c)).natAbs ≤ b := by
  unfold mark
  cases field k c with
  | none => simp [cast_zero]
  | some p =>
    obtain ⟨i,j,l⟩ := p
    by_cases hu : Fin.cases none some j = u
    · simpa only [ite_eq_left hu] using error_word k hk s i l
    simp [hu,cast_zero]

theorem error_body (hk : 4 ≤ k) (s : Ks) (c : Fin M) :
    (mag ((missing k s).2 c)).natAbs ≤ b := by
  rw [missing,← mark_stamp]
  exact error_mark k hk s none c

theorem error_mask (hk : 4 ≤ k) (s : Ks) (i : Fin N) (c : Fin M) :
    (mag ((missing k s).1 i c)).natAbs ≤ b := by
  rw [missing,← mark_stamp]
  exact error_mark k hk s (some i) c

theorem fill_bound (L : Low) (i : Fin N) (c : Fin M) :
    (mag (fill k L i c)).natAbs ≤ D := by
  cases h : low k c
  · simp [fill,h,cast_zero]
  simp only [fill,of_apply,h,ite_true]
  exact (centeredRepr_natCast_natAbs_le _).trans (L i c).val_lt.le

theorem coeff_le (C : Cmat) (i : Fin N) (l : lvl) (r : Fin m) :
    coeff k C i l r ≤ D := (ZMod.val_lt _).le

theorem cross_bound {r₀ : ℕ} (C : Cmat) (e : Body) (he : ∀ j, (mag (e j)).natAbs ≤ r₀) (c : Fin M) :
    (mag (cross k C e c)).natAbs ≤ m * (D * r₀) := by
  rw [cross]
  cases field k c with
  | none => simp [cast_zero]
  | some p =>
    obtain ⟨i,j,l⟩ := p
    by_cases hl : l.val < a
    · simp [hl,cast_zero]
    simp only [ite_eq_right hl]
    refine (centeredRepr_finset_sum_natAbs_le
      (fun r ↦ (coeff k C i l r:Q) * e (helper k j r)) Finset.univ).trans (le_trans
      (Finset.sum_le_sum (fun r _ ↦ ?_)) (show (∑ _ : Fin m, D * r₀) ≤ m * (D * r₀) by simp))
    exact (centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul
      ((centeredRepr_natCast_natAbs_le _).trans (coeff_le k C i l r)) (he _))

theorem row_bound {r₀ : ℕ} (C : Cmat) (e : Body) (he : ∀ j, (mag (e j)).natAbs ≤ r₀) (c : Fin M) :
    (mag (transform k C e c)).natAbs ≤ (1+m) * (D * r₀) := by
  rw [add_mul,one_mul]
  change (mag (stretch k e c - cross k C e c)).natAbs ≤ _
  refine (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add ?_ (cross_bound k C e he c))
  unfold stretch
  split
  · exact (centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul
      (centeredRepr_natCast_natAbs_le _) (he c))
  exact (he c).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))

end

/-! ## Negligible total cost of the error translation -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "thin" => ProbComp.sampleIID (count k) (narrow k)
local notation "b" => GSWOneCircular.weight k
local notation "D" => base k
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Low" => Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (base k))

open TFHE.NoiseBounds
local notation "mag" => LatticeCrypto.centeredRepr
local notation "E" => narrowPrecision k

def overhead := ((1 + N * (3 * scale k)) * E + N + (N+1)) * b

noncomputable def rate : ℝ :=
  Reduction.loss M (wideRadius k) (retries k) (overhead k)

theorem rate_small : negligible (fun i ↦ ENNReal.ofReal (rate i)) := by
  let h : Polynomial ℕ := Polynomial.X + 1
  let n : Polynomial ℕ := 2*h^5
  let P := (1 + n * (3*h)) * h^4 + n + (n+1)
  apply GSWOneCircular.Mask.Transport.Flood.loss_negligible overhead P
  intro i
  apply Nat.mul_le_mul
  · refine le_trans ?_ (Nat.le_succ (P.eval i))
    simp only [P,n,h,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one,dim_formula,narrowPrecision,scale,
      le_refl]
  exact Nat.le_add_left _ _

def error (C : Cmat) (s x : Ks) (e : Body) (L : Low) : Body :=
  transform k C e - binaryEmbed s ᵥ* fill k L +
    (binaryEmbed s ᵥ* (missing k x).1 - (missing k x).2)

theorem small_of_radius {r : ℕ} (hr : D * r ≤ b * E) (hk : 4 ≤ k) (C : Cmat) (s x : Ks) (e : Body)
    (h : ∀ j, (mag (e j)).natAbs ≤ r) (L : Low) (c : Fin M) :
    (mag (error k C s x e L c)).natAbs ≤ overhead k := by
  rw [error,Pi.add_apply,Pi.sub_apply,Pi.sub_apply]
  refine (centeredRepr_add_natAbs_le _ _).trans (le_trans (Nat.add_le_add
    ((centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (row_bound k C e h c)
      (HelperEntropy.inner_bound s _ D (fill_bound k L) c)))
    ((centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add
      (HelperEntropy.inner_bound s _ b (error_mask k hk x) c) (error_body k hk x c)))) ?_)
  rw [overhead,length,lower k hk]
  have hb := (big k hk).1
  calc
    _ ≤ (1 + N * (3 * scale k)) * (b * E) + N * b + (N * b + b) := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hr)
        (Nat.mul_le_mul_left _ hb)) le_rfl
    _ = _ := by ring

theorem small (hk : 4 ≤ k) (C : Cmat) (s x : Ks) (e : Body)
    (he : e ∈ support thin) (L : Low) (c : Fin M) :
    (mag (error k C s x e L c)).natAbs ≤ overhead k := by
  have h (j : Fin M) : (mag (e j)).natAbs ≤ E :=
    narrow_support_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he j)
  exact small_of_radius k (Nat.mul_le_mul_right E (big k hk).1) hk C s x e h L c

end

/-! ## Exact expression for the converted stored transcript -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Kp" => Bits (length k)
local notation "Vec" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Low" => Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (base k))

def encode (s : Ks) (A : Mask) (e : Body) : Obs := (A,binaryEmbed s ᵥ* A + e)

def input (s : Ks) (t : Kp) (A : Mask) (e : Body) : Obs :=
  encode k s A e + markBatch k (masked k t)

/-- This conversion uses the single public hint, the public hash matrix
and independent coins. Neither hidden string is an argument. -/
def convert (C : Cmat) (h : Vec) (L : Low) (f : Body) (Y : Obs) : Obs :=
  onBatch k C Y + markBatch k (disclosed k h) + (fill k L,f)

def outputMask (C : Cmat) (x : Ks) (A : Mask) (L : Low) : Mask :=
  onMasks k C A + fill k L + -(missing k x).1

theorem converted (hk : 1 ≤ k) (C : Cmat) (t : Kp) (s x : Ks) (A : Mask) (e : Body)
    (L : Low) (f : Body) :
    convert k C (hint k C t x) L f (input k s t A e) =
      encode k s (outputMask k C x A L) (error k C s x e L + f) + stamp (native k) pub x := by
  rw [convert,input,onBatch_add,add_assoc _ (onBatch k C (markBatch k (masked k t))),
    batch_cancel k hk]
  apply Prod.ext
  · simp only [Prod.fst_add,encode,onBatch,outputMask,missing,Prod.fst_sub]
    abel
  simp only [Prod.snd_add,onBatch,encode,outputMask,missing,Prod.fst_sub,error,Prod.snd_sub,
    map_add,onMasks_mul,vecMul_add,vecMul_neg,vecMul_sub]
  abel

theorem output_uniform (hk : 1 ≤ k) (C : Cmat) (x : Ks) (F : Mask → ℝ) :
    (𝔼 A, 𝔼 L, F (outputMask k C x A L)) = 𝔼 A, F A :=
  masks k hk C (-(missing k x).1) F

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePad

import FormalProof4FHE.LWE.GSWOneCircularNativeNoisyConvert

/-! # Controlling the two error sources in the original stored view -/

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

/-! ## Bounding helper marks, rounding and the additive hint error -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Q" => ZMod (modulus k)
local notation "q" => modulus k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "lvl" => Fin Wg
local notation "b" => GSWOneCircular.weight k
local notation "Δ" => NativePad.base k
local notation "E" => narrowPrecision k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "R" => ZMod (base k)
local notation "a" => depth k
local notation "m" => length k
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "γ" => unit k

open NativePad (cast_zero)

theorem bit_le (x : Ks) (i : Fin N) :
    (mag (binaryEmbed x i : Q)).natAbs ≤ 1 := by
  cases hx : x i
  · simp [binaryEmbed,hx,cast_zero]
  simpa [binaryEmbed,hx] using @centeredRepr_natCast_natAbs_le q _ 1

theorem low_le (hk : 6 ≤ k) (x : Ks) (i : Fin N) (l : lvl) (hl : l.val < a) :
    (mag (message k x i l)).natAbs ≤ b := by
  rw [message,show (2:Q)^l.val = ↑((2:ℕ)^l.val) by simp]
  refine (centeredRepr_mul_natAbs_le _ _).trans ((Nat.mul_le_mul
    (bit_le k x i) (centeredRepr_natCast_natAbs_le _)).trans ?_)
  rw [one_mul]
  exact (Nat.pow_le_pow_right (by decide) hl.le).trans (big k hk).2

theorem helper_le (hk : 6 ≤ k) (t : Kp) (i : Fin N) (l : lvl) :
    (mag (masked k t i l)).natAbs ≤ b := by
  have hb : γ ≤ b := (Nat.le_mul_of_pos_right _ (NeZero.pos Δ)).trans_eq (unit_times k hk)
  have ht (r : Fin m) : (mag (lift k (binaryEmbed t r))).natAbs ≤ b := by
    cases hr : t r
    · simp [binaryEmbed,hr,lift,cast_zero]
    have hh : lift k 1 = (γ:Q) := by simpa using lift_nat k hk 1
    simp only [binaryEmbed,hr,ite_true,hh]
    exact (centeredRepr_natCast_natAbs_le _).trans hb
  unfold masked
  split
  · exact ht _
  simp [cast_zero]

theorem rounding (x : Ks) (i : Fin N) (l : lvl) :
    (mag (message k x i l - (b:Q) * (atLevel k l:Q) * (binaryEmbed x i:Q))).natAbs ≤ b := by
  by_cases h : x i = true
  · simp only [message,binaryEmbed,h,ite_true,one_mul,mul_one,atLevel]
    have he : (2:Q)^l.val - (b:Q) * ↑(2^l.val / b : ℕ) = ↑(2^l.val % b : ℕ) := by
      rw [sub_eq_iff_eq_add,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,Nat.cast_pow,
        Nat.cast_ofNat]
    rw [he]
    exact (centeredRepr_natCast_natAbs_le _).trans
      (Nat.mod_lt _ (show 0 < b by unfold GSWOneCircular.weight; positivity)).le
  simp [message,binaryEmbed,h,cast_zero]

theorem noise_le (hk : 6 ≤ k) (l : lvl) (z : R) (hz : (mag z).natAbs ≤ E) :
    (mag ((atLevel k l:Q) * lift k z)).natAbs ≤ b * E := by
  rw [lift_eq k hk]
  refine (centeredRepr_mul_natAbs_le _ _).trans ((Nat.mul_le_mul
    ((centeredRepr_natCast_natAbs_le _).trans (level_le k hk l))
    ((HelperEntropy.high_bound _ z).trans (Nat.mul_le_mul_left _ hz))).trans ?_)
  rw [← mul_assoc,mul_comm Δ,unit_times k hk]

theorem word_le (hk : 6 ≤ k) (t : Kp) (x : Ks) (η : V) (hη : ∀ i, (mag (η i)).natAbs ≤ E)
    (i : Fin N) (l : lvl) :
    (mag (message k x i l - imprint k t (offset k x η) i l)).natAbs ≤ (E+2) * b := by
  by_cases hl : l.val < a
  · rw [imprint,ite_eq_left hl]
    refine (centeredRepr_sub_natAbs_le _ _).trans ((Nat.add_le_add
      (low_le k hk x i l hl) (helper_le k hk t i l)).trans ?_)
    rw [add_mul,two_mul]
    omega
  rw [imprint,ite_eq_right hl,offset_eq k hk,← sub_sub]
  refine (centeredRepr_sub_natAbs_le _ _).trans ((Nat.add_le_add
    (rounding k x i l) (noise_le k hk l _ (hη i))).trans ?_)
  rw [add_mul,two_mul,mul_comm E]
  omega

theorem mark_le (hk : 6 ≤ k) (t : Kp) (x : Ks) (η : V) (hη : ∀ i, (mag (η i)).natAbs ≤ E)
    (u : Option (Fin N)) (c : Fin M) :
    (mag (mark k (message k x) u c -
      mark k (imprint k t (offset k x η)) u c)).natAbs ≤ (E+2) * b := by
  unfold mark
  cases field k c with
  | none => simp [cast_zero]
  | some p =>
    obtain ⟨i,j,l⟩ := p
    by_cases hu : Fin.cases none some j = u
    · simpa only [ite_eq_left hu] using word_le k hk t x η hη i l
    simp [hu,cast_zero]

theorem missing_le (hk : 6 ≤ k) (t : Kp) (x : Ks) (η : V) (hη : ∀ i, (mag (η i)).natAbs ≤ E) :
    (∀ i c, (mag ((missing k t x η).1 i c)).natAbs ≤ (E+2) * b) ∧
    (∀ c, (mag ((missing k t x η).2 c)).natAbs ≤ (E+2) * b) := by
  rw [missing,← mark_stamp]
  exact ⟨fun i c ↦ mark_le k hk t x η hη (some i) c,fun c ↦ mark_le k hk t x η hη none c⟩

end

/-! ## Total error in the stored view at both moduli -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Q" => ZMod (modulus k)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "lvl" => Fin Wg
local notation "b" => GSWOneCircular.weight k
local notation "E" => narrowPrecision k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "thin" => ProbComp.sampleIID (count k) (narrow k)
local notation "D" => base k
local notation "a" => depth k
local notation "m" => length k
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)

open NativePad (cast_zero)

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

theorem row_le (hk : 6 ≤ k) (C : Cmat) (e : Body) (he : ∀ j, (mag (e j)).natAbs ≤ E)
    (c : Fin M) :
    (mag (transform k C e c)).natAbs ≤ (1+m) * E * b := by
  change (mag (e c - cross k C e c)).natAbs ≤ _
  refine (centeredRepr_sub_natAbs_le _ _).trans
    ((Nat.add_le_add (he c) (cross_bound k C e he c)).trans ?_)
  calc
    _ ≤ b * E + m * (b * E) :=
      Nat.add_le_add (Nat.le_mul_of_pos_left _ (show 0 < b by unfold GSWOneCircular.weight; positivity))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (big k hk).1))
    _ = _ := by ring

def overhead := ((1 + N * (5 * scale k)) * E + (N+1) * (E+2)) * b

theorem small (hk : 6 ≤ k) (C : Cmat) (t : Kp) (s x : Ks) (η : V)
    (hη : ∀ i, (mag (η i)).natAbs ≤ E) (e : Body) (he : e ∈ support thin) (c : Fin M) :
    (mag (error k C t s x η e c)).natAbs ≤ overhead k := by
  have hv (j : Fin M) : (mag (e j)).natAbs ≤ E :=
    narrow_support_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he j)
  obtain ⟨hm,hb⟩ := missing_le k hk t x η hη
  rw [error,Pi.sub_apply,Pi.add_apply]
  refine (centeredRepr_sub_natAbs_le _ _).trans ((Nat.add_le_add
    ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add
      (row_le k hk C e hv c) (HelperEntropy.inner_bound s _ _ hm c))) (hb c)).trans ?_)
  rw [overhead,length,lower k hk]
  exact le_of_eq (by ring)

noncomputable def rate : ℝ :=
  Reduction.loss M (wideRadius k) (retries k) (overhead k)

theorem rate_small : negligible (fun i ↦ ENNReal.ofReal (rate i)) := by
  let h : Polynomial ℕ := Polynomial.X + 1
  let n : Polynomial ℕ := 2*h^5
  let P := (1 + n * (5*h)) * h^4 + (n+1) * (h^4+2)
  apply GSWOneCircular.Mask.Transport.Flood.loss_negligible overhead P
  intro i
  apply Nat.mul_le_mul
  · refine le_trans ?_ (Nat.le_succ (P.eval i))
    simp only [P,n,h,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one,dim_formula,narrowPrecision,scale,
      le_refl]
  exact Nat.le_add_left _ _

abbrev errors : ProbComp (V) := ProbComp.sampleIID N (noise k)

theorem errors_bound (η : V) (hη : η ∈ support (errors k)) :
    ∀ i, (mag (η i)).natAbs ≤ E :=
  fun i ↦ support_bound k (η i)
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply N (fun _ ↦ noise k) η hη i)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeNoisy

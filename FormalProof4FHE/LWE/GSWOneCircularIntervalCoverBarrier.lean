import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverSIS

/-! # A short row relation excludes every passing public tensor certificate -/

open Matrix OracleComp
open scoped Classical BigOperators FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Barrier
open Recycle Third TFHE.NoiseBounds GSWSelfKey
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Security (first second distinct)

variable {q n r : ℕ} [NeZero q]
local notation "V" => Fin n → ZMod q
local notation "M" => Matrix (Fin n) (Fin r) (ZMod q)

def mag (x : ZMod q) := (LatticeCrypto.centeredRepr x).natAbs

variable (A : Matrix (Fin n) (Fin r) (ZMod q)) (H : Digits q r)
  (u v : Fin n) (W E : ℕ) (z : Fin n → ZMod q)

def delta (i j : Fin n) := Gates.Correction.discrepancy (rows.symm A) (model H) u v W i j

omit [NeZero q] in
theorem contraction :
    (∑ i, ∑ j, phi A H i j * (z i * z j)) =
    ∑ t, H t * ((z ᵥ* A) t.1 * (z ᵥ* A) t.2) := by
  simp only [phi,vecMul,dotProduct,Finset.sum_mul,Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => arg 2; ext t; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

omit [NeZero q] in
theorem identity :
    (W : ZMod q) * (z u * z v) =
    (∑ t, H t * ((z ᵥ* A) t.1 * (z ᵥ* A) t.2)) -
    ∑ i, ∑ j, delta A H u v W i j * (z i * z j) := by
  have he (i j) : delta A H u v W i j =
      phi A H i j - (if i = u ∧ j = v then (W : ZMod q) else 0) := by
    simp only [delta,Gates.Correction.discrepancy,Tensor.Frame.imageAt,reduced,ZMod.coe_valMinAbs]
    rfl
  rw [← contraction]
  simp only [he,sub_mul,Finset.sum_sub_distrib,sub_sub_cancel]
  simp [ite_mul,ite_and]

theorem obstruction (hz : ∀ i, mag (z i) ≤ 2) (he : ∀ t, mag ((z ᵥ* A) t) ≤ E) :
    mag ((W : ZMod q) * (z u * z v)) ≤ 4 * score A H u v W E := by
  rw [identity]
  have hm (t) : mag (H t) ≤ (H t).valMinAbs.natAbs := by
    simpa only [ZMod.coe_valMinAbs,mag] using
      centeredRepr_intCast_natAbs_le (q := q) (H t).valMinAbs
  have hd (i j) : mag (delta A H u v W i j) ≤ (delta A H u v W i j).val := by
    simpa only [ZMod.natCast_zmod_val,mag] using
      centeredRepr_natCast_natAbs_le (q := q) (delta A H u v W i j).val
  refine (centeredRepr_sub_natAbs_le _ _).trans (le_trans (b :=
    (∑ t, (H t).valMinAbs.natAbs)*(E*E) +
    (∑ i, ∑ j, (delta A H u v W i j).val)*4) ?_ ?_)
  · apply Nat.add_le_add
    · rw [Finset.sum_mul]
      exact (centeredRepr_finset_sum_natAbs_le _ _).trans (Finset.sum_le_sum fun t _ ↦
        (centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul (hm t)
          ((centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul (he _) (he _)))))
    · simp only [Finset.sum_mul]
      exact (centeredRepr_finset_sum_natAbs_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        (centeredRepr_finset_sum_natAbs_le _ _).trans (Finset.sum_le_sum fun j _ ↦
          (centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul (hd i j)
            ((centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul (hz _) (hz _))))))
  · unfold score delta
    omega

def insertBody (u v : Fin n) (X : BatchTranscript (ZMod q) n r) : M :=
  Matrix.of fun i t ↦ if i = u then X.2 t + X.1 v t else X.1 i t

def relation (u v : Fin n) (s : Fin n → Bool) : V :=
  fun i ↦ (if i = u then 1 else 0) - binaryEmbed s i - (if i = v then 1 else 0)

omit [NeZero q] in
theorem residual (hu : u ≠ v) (s : Fin n → Bool) (hs : s u = false)
    (e : Fin r → ZMod q) :
    relation (q := q) u v s ᵥ* insertBody u v (A,binaryEmbed s ᵥ* A + e) = e := by
  funext t
  have ht (i : Fin n) : binaryEmbed s i *
      insertBody u v (A,binaryEmbed s ᵥ* A + e) i t = binaryEmbed s i * A i t := by
    by_cases hi : i = u
    · simp [hi,hs,binaryEmbed]
    simp [insertBody,hi]
  simp only [vecMul,dotProduct,relation,sub_mul,Finset.sum_sub_distrib,ht,ite_mul,
    one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [insertBody,Ne.symm hu,vecMul,dotProduct]
  ring

theorem reject (hu : u ≠ v) (s : Fin n → Bool) (hs : s u = false)
    (e : Fin r → ZMod q) (he : ∀ t, mag (e t) ≤ E) (hq : 4*W < q) :
    W ≤ 4 * score (insertBody u v (A,binaryEmbed s ᵥ* A + e)) H u v W E := by
  have hh : ∀ i, mag (relation (q := q) u v s i) ≤ 2 := by
    intro i
    let a : ℤ := (if i = u then 1 else 0) - (if s i then 1 else 0) -
      (if i = v then 1 else 0)
    have ht : relation (q := q) u v s i = (a : ZMod q) := by
      simp [relation,a,binaryEmbed,apply_ite Int.cast]
    rw [ht]
    apply (centeredRepr_intCast_natAbs_le _).trans
    unfold a
    split_ifs <;> norm_num
  refine le_trans ?_ (obstruction (insertBody u v (A,binaryEmbed s ᵥ* A + e)) H u v W E
    (relation u v s) hh (by rw [residual A u v hu s hs e]; exact he))
  let a : ℤ := -((W:ℤ) * (if s v then 2 else 1))
  have h : (W : ZMod q) * (relation u v s u * relation u v s v) = (a : ZMod q) := by
    cases hv : s v <;> simp [relation,hs,hu,Ne.symm hu,hv,binaryEmbed,a]
    ring
  rw [h,mag,LatticeCrypto.centeredRepr_intCast_eq]
  all_goals unfold a; split <;> omega

theorem margins {k : ℕ} (hk : Ready k) :
    4*precision k < 2^levelAt k ∧ 4*2^levelAt k < modulus k := by
  have hb : 8 ≤ factorBits k := by have := (factor_bounds k).1; omega
  have he : factorBits k ^ 2 * precision k = 2^levelAt k := by
    have ht := hk.2
    have hh : scale k ≤ scale k ^ 2 := Nat.le_self_pow (by decide) _
    unfold factorBits precision levelAt
    rw [← pow_mul,← pow_add]
    exact congrArg (fun i : ℕ ↦ (2:ℕ)^i) (by omega)
  rw [← he,← accuracy hk,← mul_assoc 4]
  have hp : 0 < precision k := by unfold precision; positivity
  constructor <;> apply Nat.mul_lt_mul_of_pos_right _ hp
  · nlinarith
  · rw [show factorBits k ^ 4 = factorBits k ^ 2 * factorBits k ^ 2 by ring]
    exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Barrier

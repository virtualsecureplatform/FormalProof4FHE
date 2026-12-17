import FormalProof4FHE.LWE.GSWOneCircularWeightedTransfer

/-! # A single hidden matrix row suffices to smooth the correlated response -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Row
open Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Retain (Bits Layout hidden)
open Extract.Internal (pad observer)
open Energy (centered cost power)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)

section Algebra
variable {q d : ℕ} [NeZero q] (i : Fin d) (v : Vec q d)
local notation "T" => Matrix (Fin d) (Fin d) (ZMod q)

def pivot : Vec q d := Pi.single i 1

def change : T := 1 + vecMulVec (pivot i) (v - pivot i)

def undo : T := 1 - vecMulVec (pivot i) ((v i)⁻¹ • (v - pivot i))

omit [NeZero q] in
theorem act : pivot i ᵥ* change i v = v := by
  simp [change, vecMul_add, vecMul_vecMulVec, pivot, dotProduct_single]

omit [NeZero q] in
theorem inverse (hu : IsUnit (v i)) : change i v * undo i v = 1 := by
  let w := v - pivot i
  let A := vecMulVec (pivot i) w
  have he : A * A = (v i - 1) • A := by
    simp [A, vecMulVec_mul_vecMulVec, pivot, dotProduct_single, w]
  have hh : undo i v = 1 - (v i)⁻¹ • A := by simp [undo, A, w]
  rw [hh]
  change (1 + A) * (1 - (v i)⁻¹ • A) = 1
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul, he,
    sub_smul, one_smul, add_sub_cancel, smul_smul, ZMod.inv_mul_of_unit _ hu, one_smul]
  abel

theorem adjacent (x : ZMod q) (hq : ∃ r, q = 2^r) : IsUnit x ∨ IsUnit (x+1) := by
  obtain ⟨r, hr⟩ := hq
  have unit (a : ℕ) (ha : Odd a) : IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime, hr]
    exact ha.coprime_two_right.pow_right r
  by_cases h : Odd x.val
  · left
    simpa using unit x.val h
  · right
    have ho : Odd (x.val+1) := by rw [Nat.odd_iff] at *; omega
    simpa using unit _ ho

end Algebra

variable (O : ∀ k, ViewObserver k) (L : ∀ k, Layout k) (k : ℕ)
local notation "D" => dimension k
local notation "Q" => modulus k
local notation "S" => Bits (hidden k)
local notation "M" => Seed Q D (size k)
local notation "V" => Vec Q (size k)
local notation "T" => Matrix (Fin (size k)) (Fin (size k)) (ZMod Q)
local notation "HMat" => Matrix (Fin (size k)) (Index D) (ZMod Q)

noncomputable def value (C : M) (s : S) (v : V) :=
  centered O L k C (hash (cutoff k) C (pad (L k) s) + v) s

noncomputable def moment (v : V) := 𝔼 C : M, 𝔼 s : S, value O L k C s v ^ 2

theorem rotate (P U : T) (hu : P * U = 1) (C : M) (s : S) (v : V) :
    value O L k (C * P) s (v ᵥ* P) = value O L k C s v := by
  have hr : U * P = 1 := mul_eq_one_comm.mp hu
  let e : Equiv.Perm HMat := {
    toFun := fun H ↦ U * H
    invFun := fun H ↦ P * H
    left_inv := fun H ↦ by simp [← Matrix.mul_assoc, hu]
    right_inv := fun H ↦ by simp [← Matrix.mul_assoc, hr] }
  have eq (H : HMat) : C * P * e H = C * H := by
    change C * P * (U * H) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hu, Matrix.one_mul]
  have he : evalDist (Projection.query O L k (C * P)
      (hash (cutoff k) (C * P) (pad (L k) s) + v ᵥ* P) s) =
      evalDist (Projection.query O L k C (hash (cutoff k) C (pad (L k) s) + v) s) := by
    unfold Projection.query
    conv_lhs => rw [← evalDist_bind_bijective_uniform_cross e e.bijective]
    refine evalDist_bind_congr' _ fun H ↦ ?_
    simp only [eq, hash, add_vecMul, vecMul_vecMul]
    simp only [e, Equiv.coe_fn_mk, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hb : Energy.baseline O L k (C * P) = Energy.baseline O L k C := by
    unfold Energy.baseline
    apply congrArg ENNReal.toReal
    apply probOutput_congr rfl
    unfold Energy.random
    conv_lhs => rw [← evalDist_bind_bijective_uniform_cross e e.bijective]
    refine evalDist_bind_congr' _ fun H ↦ ?_
    simp only [finish, eq]
  unfold value centered
  rw [hb]
  exact congrArg (fun p : ℝ≥0∞ ↦ p.toReal - Energy.baseline O L k C)
    (probOutput_congr (show true = true from rfl) he)

theorem same (i : Fin (size k)) (v : V) (hv : IsUnit (v i)) :
    moment O L k (pivot i) = moment O L k v := by
  let P := change i v
  let U := undo i v
  have hu : P * U = 1 := inverse i v hv
  have hr : U * P = 1 := mul_eq_one_comm.mp hu
  let e : Equiv.Perm M := {
    toFun := fun C ↦ C * P
    invFun := fun C ↦ C * U
    left_inv := fun C ↦ by simp [Matrix.mul_assoc, hu]
    right_inv := fun C ↦ by simp [Matrix.mul_assoc, hr] }
  refine Fintype.expect_equiv e _ _ fun C ↦ Finset.expect_congr rfl fun s _ ↦ ?_
  have h := rotate O L k P U hu C s (pivot i)
  unfold P at h
  rw [act] at h
  exact congrArg (fun x : ℝ ↦ x^2) h.symm

theorem average : (𝔼 v, moment O L k v) = power O L k := by
  unfold moment power
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun C _ ↦ ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  exact Fintype.expect_equiv (Equiv.addLeft (hash (cutoff k) C (pad (L k) s))) _ _ fun _ ↦ rfl

theorem bound (i : Fin (size k)) : moment O L k (pivot i) ≤ 2 * power O L k := by
  have hp (v : V) : 0 ≤ moment O L k v :=
    Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have he : (𝔼 v, moment O L k (v + pivot i)) = power O L k :=
    (Fintype.expect_equiv (Equiv.addRight (pivot i)) _ (moment O L k) fun _ ↦ rfl).trans
      (average O L k)
  rw [two_mul]
  conv_rhs => lhs; rw [← average]
  conv_rhs => rhs; rw [← he]
  rw [← Finset.expect_add_distrib]
  refine (Finset.expect_const (Finset.univ_nonempty (α := V)) _).symm.le.trans ?_
  refine Finset.expect_le_expect fun v _ ↦ ?_
  rcases adjacent (v i) (by unfold modulus; exact ⟨_,rfl⟩) with h|h
  · rw [same O L k i v h]
    exact le_add_of_nonneg_right (hp _)
  · have ht : IsUnit ((v + pivot i : V) i) := by simpa [pivot] using h
    rw [same O L k i _ ht]
    exact le_add_of_nonneg_left (hp _)

noncomputable def mean (v : V) := 𝔼 C : M, 𝔼 s : S, value O L k C s v

noncomputable def gap (i : Fin (size k)) :=
  |mean O L k 0 - mean O L k (pivot i)|

theorem row_law (i : Fin (size k)) (C : M) (s : S) :
    Projection.query O L k C (hash (cutoff k) C (pad (L k) s) + pivot i) s =
      (do
        let H ← $ᵗ HMat
        let E ← matrixErrorSampler (dimension k + Nat.choose (dimension k) 2) (Nat.choose (dimension k) 2) (narrow k)
        let x := pad (L k) s
        observer O L k (C * H + E, hash (cutoff k) C x ᵥ* H +
          Pairs.bottom (cutoff k) x E + H.row i)) := by
  simp only [Projection.query, add_vecMul, pivot, single_vecMul, one_smul, add_right_comm]

theorem gap_eq (i : Fin (size k)) :
    gap O L k i = |𝔼 C : M, 𝔼 s : S,
      (Projection.response O L k C (hash (cutoff k) C (pad (L k) s)) s -
       Projection.response O L k C (hash (cutoff k) C (pad (L k) s) + pivot i) s)| := by
  simp only [gap, mean, value, centered, add_zero, Finset.expect_sub_distrib,
    sub_sub_sub_cancel_right]

theorem comparison (i : Fin (size k)) :
    |Transfer.reused O L k - gap O L k i| ^ 2 ≤ 2 * power O L k := by
  have h0 : Transfer.reused O L k = |mean O L k 0| := by
    simp only [Transfer.reused, mean, value, add_zero]
  rw [h0, gap]
  refine le_trans ?_ (bound O L k i)
  have h := abs_abs_sub_abs_le (mean O L k 0) (mean O L k 0 - mean O L k (pivot i))
  rw [sub_sub_cancel] at h
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  rw [sq_abs]
  exact (Moment.mean_square _).trans (Finset.expect_le_expect fun _ _ ↦ Moment.mean_square _)

attribute [local instance] Retain.full_ne

theorem circular_iff_row (i : ∀ k, Fin (size k))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k)))
    (hr : negligibleTest (fun k ↦ row (narrow k) (Internal.genuine O L k)))
    (hi : negligibleTest (fun k ↦ row (narrow k) (Internal.random O L k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost O L k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (gap O L k (i k))) := by
  rw [Transfer.circular_iff_reused O L hz hr hi]
  have hp := Energy.negligible_power O L hc
  have h : negligible (fun j ↦ ENNReal.ofReal |Transfer.reused O L j - gap O L j (i j)|) := by
    apply Tangent.Joint.decay
    refine negligible_of_le ?_ (negligible_ofReal_add hp hp)
    intro j
    exact ENNReal.ofReal_le_ofReal (by rw [← two_mul]; exact comparison O L j (i j))
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro j
    exact ENNReal.ofReal_le_ofReal (by
      linarith [neg_le_abs (Transfer.reused O L j - gap O L j (i j))])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro j
    exact ENNReal.ofReal_le_ofReal (by
      linarith [le_abs_self (Transfer.reused O L j - gap O L j (i j))])

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Row

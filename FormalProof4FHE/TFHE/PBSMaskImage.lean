module

public import FormalProof4FHE.TFHE.PBSSpectrum

@[expose] public section

/-!
# Which translations can a fresh TFHEpp mask realize?

Work directly in the integer coefficient representation used by the execution.
Modulo the word size, rotation-stable additive subgroups form a chain. The
proof uses the difference operator 1-X and its index-two image. Consequently
multiplying by any nonzero stock digit polynomial and then by a nontrivial
rotation difference can realize *every* coefficientwise multiple of 128.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open Words Words.Fourier
open scoped BigOperators

noncomputable section

def rot (r : ℤ) : AddMonoid.End Poly where
  toFun x i := value x (i.val-r)
  map_zero' := by ext; simp [value]
  map_add' x y := by ext; simp [value, mul_add]

theorem rot_apply (r : ℤ) (x : Poly) (i : Index) : rot r x i = value x (i.val-r) := rfl

theorem value_rot (r : ℤ) (x : Poly) (j : ℤ) :
    value (rot r x) j = value x (j-r) :=
  (compatible_extend (fun _ => x) false j r).symm

theorem value_index (x : Poly) (i : Index) : value x i.val = x i :=
  extend_at (fun _ => x) false i

theorem rot_rot (r s : ℤ) (x : Poly) : rot r (rot s x) = rot (r+s) x := by
  funext i
  rw [rot_apply, value_rot, sub_sub, rot_apply]

theorem rot_period (r : ℤ) (x : Poly) (h : r % 2048 = 0) : rot r x = x := by
  funext i
  have hp : position (i.val-r) = i := by apply Fin.ext; simp only [position]; omega
  have hs : sign (i.val-r) = 1 := by unfold sign; split <;> omega
  rw [rot_apply, value, hp, hs, one_mul]

theorem rot_half (r : ℤ) (x : Poly) (h : r % 2048 = 1024) : rot r x = -x := by
  funext i
  have hp : position (i.val-r) = i := by apply Fin.ext; simp only [position]; omega
  have hs : sign (i.val-r) = -1 := by unfold sign; split <;> omega
  rw [rot_apply, value, hp, hs, neg_one_mul, Pi.neg_apply]

def diffOp : AddMonoid.End Poly := 1 - rot 1

private theorem diff_apply (x : Poly) : diffOp x = x - rot 1 x := rfl

private theorem end_mul (a b : AddMonoid.End Poly) (x : Poly) : (a*b) x = a (b x) := rfl

/-- In characteristic two, (1-X)^(2^n) reduces to 1-X^(2^n).
At n=10, X^1024 acts as -1, so the result is even. -/
private theorem frobenius (n : ℕ) (x : Poly) (i : Index) :
    (diffOp^(2^n)) x i ≡ x i - rot (2^n) x i [ZMOD 2] := by
  induction n generalizing x i with
  | zero => simp only [pow_zero, pow_one, diff_apply, Pi.sub_apply, Int.ModEq.refl]
  | succ n ih =>
    rw [pow_succ, mul_two, pow_add, end_mul, pow_succ, mul_two]
    apply (ih _ i).trans
    have h : rot (2^n) ((diffOp^(2^n)) x) i ≡ rot (2^n) (x - rot (2^n) x) i [ZMOD 2] :=
      (ih x (position (i.val - (2:ℤ)^n))).mul_left _
    apply ((ih x i).sub h).trans
    rw [map_sub, rot_rot, Pi.sub_apply]
    unfold Int.ModEq
    omega

private theorem diff_even (x : Poly) : ∃ y : Poly, (diffOp^1024) x = (2 : ℕ) • y := by
  refine ⟨fun i => (diffOp^1024) x i / 2, ?_⟩
  funext i
  have h := frobenius 10 x i
  rw [rot_half _ x (by decide), Pi.neg_apply] at h
  change (diffOp^1024) x i % 2 = (x i - -x i) % 2 at h
  rw [Pi.smul_apply, two_smul]
  omega

private theorem diff_power (n : ℕ) (x : Poly) :
    ∃ y : Poly, (diffOp^(1024*n)) x = (2^n:ℕ) • y := by
  induction n generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := diff_even x
    obtain ⟨v, hv⟩ := ih u
    exact ⟨v, by rw [Nat.mul_succ, pow_add, end_mul, hu, map_nsmul, hv, smul_smul, pow_succ']⟩

/-- A discrete antiderivative exists for every vector of even total.
Subtracting half the total makes the wrap at position zero negacyclic. -/
private theorem diff_range (x : Poly) (h : (∑ i, x i) % 2 = 0) :
    ∃ y, diffOp y = x := by
  let f (k : ℕ) : ℤ := if hk : k < 1024 then x ⟨k,hk⟩ else 0
  let s (k : ℕ) := ∑ j ∈ Finset.range k, f j
  have hf (i : Index) : f i.val = x i := by simp [f, i.isLt]
  have hs : s 1024 = ∑ i, x i := by
    rw [show s 1024 = _ from (Fin.sum_univ_eq_sum_range f 1024).symm]
    simp_rw [hf]
  refine ⟨fun i => s (i.val+1) - s 1024 / 2, ?_⟩
  funext i
  have hstep : s (i.val+1) = s i.val + x i := by rw [← hf]; exact Finset.sum_range_succ _ _
  rw [diff_apply, Pi.sub_apply, rot_apply, value]
  by_cases hi : i.val = 0
  · have hp : (position (i.val-1)).val = 1023 := by simp only [position]; omega
    have ht : sign (i.val-1) = -1 := by unfold sign; split <;> omega
    have hz : s i.val = 0 := by simp [hi, s]
    rw [hp, ht, neg_one_mul, show 1023+1 = 1024 from rfl]
    omega
  · have hp : (position (i.val-1)).val + 1 = i.val := by simp only [position]; omega
    have ht : sign (i.val-1) = 1 := by unfold sign; split <;> omega
    rw [hp, ht, one_mul]
    omega

private def Stable (S : AddSubgroup Poly) : Prop := ∀ x ∈ S, diffOp x ∈ S

private theorem stable_pow {S : AddSubgroup Poly} (hs : Stable S)
    {x : Poly} (hx : x ∈ S) (k : ℕ) : (diffOp^k) x ∈ S := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ', end_mul]; exact hs _ ih

/-- If S contains an odd-total vector v, every x equals a multiple
of v plus a difference. Descend from S containing all kth differences
to S containing all vectors. -/
private theorem full_of_odd {S : AddSubgroup Poly} (hs : Stable S)
    {v : Poly} (hv : v ∈ S) (ho : (∑ i, v i) % 2 ≠ 0)
    (k : ℕ) (hk : ∀ x, (diffOp^k) x ∈ S) : ∀ x, x ∈ S := by
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    apply ih
    intro x
    let a := ∑ i, x i
    have hr : (∑ i, (x - a • v) i) % 2 = 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      rw [Int.sub_emod, Int.mul_emod, show (∑ i, v i) % 2 = 1 by omega]
      simp [a]
    obtain ⟨y, hy⟩ := diff_range _ hr
    have he : x = diffOp y + a • v := (eq_sub_iff_add_eq.mp hy).symm
    rw [he, map_add, map_zsmul]
    apply S.add_mem _ (S.zsmul_mem (stable_pow hs hv k) _)
    rw [← end_mul, ← pow_succ]
    exact hk _

private theorem lift_le {S T : AddSubgroup Poly} {k : ℕ}
    (hs : Stable S) (hk : ∀ x, (diffOp^k) x ∈ S)
    (h : ¬∀ x, x ∈ S) (hpre : S.comap diffOp ≤ T.comap diffOp) : S ≤ T := by
  intro x hx
  have he : (∑ i, x i) % 2 = 0 := by
    by_contra ho
    exact h (full_of_odd hs hx ho k hk)
  obtain ⟨y, rfl⟩ := diff_range x he
  exact hpre (show y ∈ S.comap diffOp from hx)

/-- Each proper subgroup here lies inside the image of 1-X. Pull
both back along 1-X, compare them with k reduced by one, and lift
the inclusion. At k = 1024 * 32 this covers all subgroups containing
the word-modulus lattice. -/
private theorem chain (k : ℕ) (S T : AddSubgroup Poly) (hs : Stable S) (ht : Stable T)
    (hk : ∀ x, (diffOp^k) x ∈ S) (hl : ∀ x, (diffOp^k) x ∈ T) : S ≤ T ∨ T ≤ S := by
  induction k generalizing S T with
  | zero =>
    right
    intro x _
    simpa using hk x
  | succ k ih =>
    by_cases h : ∀ x, x ∈ S
    · exact .inr fun x _ => h x
    by_cases g : ∀ x, x ∈ T
    · exact .inl fun x _ => g x
    apply Or.imp (lift_le hs hk h) (lift_le ht hl g)
    apply ih (S.comap diffOp) (T.comap diffOp) (fun x hx => hs _ hx) (fun x hx => ht _ hx)
    · intro x; change diffOp ((diffOp^k) x) ∈ S; rw [← end_mul, ← pow_succ']; exact hk x
    · intro x; change diffOp ((diffOp^k) x) ∈ T; rw [← end_mul, ← pow_succ']; exact hl x

def Congr (x y : Poly) (q : ℤ := 2^32) : Prop := ∀ i, x i ≡ y i [ZMOD q]

theorem Congr.rotated {x y : Poly} {q : ℤ} (h : Congr x y q) (r : ℤ) :
    Congr (rot r x) (rot r y) q := fun _ => (h _).mul_left _

private def imageMod (f : AddMonoid.End Poly) (q : ℤ) : AddSubgroup Poly where
  carrier := {x | ∃ y, Congr (f y) x q}
  zero_mem' := ⟨0, by rw [map_zero]; exact fun _ => Int.ModEq.refl _⟩
  add_mem' := by
    rintro x y ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨v+w, by rw [map_add]; exact fun i => (hv i).add (hw i)⟩
  neg_mem' := by
    rintro x ⟨v, hv⟩
    exact ⟨-v, by rw [map_neg]; exact fun i => (hv i).neg⟩

private theorem image_stable {f : AddMonoid.End Poly} (hf : ∀ y, f (rot 1 y) = rot 1 (f y))
    (q : ℤ) : Stable (imageMod f q) := by
  rintro x ⟨y, hy⟩
  refine ⟨diffOp y, ?_⟩
  rw [diff_apply, map_sub, hf, diff_apply]
  exact fun i => (hy i).sub (hy.rotated 1 i)

private theorem image_large (f : AddMonoid.End Poly) {q : ℤ} (hq : q ∣ 2^32) (x : Poly) :
    (diffOp^(1024*32)) x ∈ imageMod f q := by
  obtain ⟨y, hy⟩ := diff_power 32 x
  refine ⟨0, ?_⟩
  rw [map_zero, hy]
  intro i
  rw [Pi.zero_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact Int.modEq_iff_dvd.mpr (by rw [sub_zero]; exact dvd_mul_of_dvd_left hq _)

/-- A single coefficient outside the smaller subgroup suffices. -/
private theorem realize {f : AddMonoid.End Poly} (hf : ∀ y, f (rot 1 y) = rot 1 (f y))
    {q : ℤ} (hq : q ∣ 2^32) (v : Poly) (i : Index) (hi : f v i % q ≠ 0) (z : Poly) :
    ∃ u, Congr (f u) (q • z) := by
  have h0 : ∀ y, (0 : AddMonoid.End Poly) (rot 1 y) = rot 1 ((0 : AddMonoid.End Poly) y) := by simp
  rcases chain _ _ _ (image_stable hf (2^32)) (image_stable h0 q)
      (image_large _ (dvd_refl _)) (image_large _ hq) with h|h
  · obtain ⟨_, hu⟩ := h (show f v ∈ imageMod f (2^32) from ⟨v, fun _ => Int.ModEq.refl _⟩)
    exact (hi (by simpa [Int.ModEq] using (hu i).symm)).elim
  · apply h
    refine ⟨0, ?_⟩
    intro j
    simp [Int.ModEq]

def mulPoly (d : Poly) : AddMonoid.End Poly where
  toFun := convolution d
  map_zero' := by ext; simp [convolution, value]
  map_add' x y := by ext; simp [convolution, value, mul_add, Finset.sum_add_distrib]

set_option maxRecDepth 8192 in
theorem mulPoly_apply (d x : Poly) : mulPoly d x = convolution d x := rfl

theorem mul_rot (d x : Poly) (r : ℤ) : mulPoly d (rot r x) = rot r (mulPoly d x) := by
  funext j
  rw [rot_apply, value, mulPoly_apply, mulPoly_apply]
  rw [convolution, convolution, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := compatible_extend (fun _ => x) false (j.val-r) i.val
  rw [value_rot, sub_right_comm, mul_left_comm (sign _)]
  exact congrArg (d i * ·) h

def basisZero : Poly := fun i => if i = 0 then 1 else 0

private theorem mul_basis (d : Poly) : mulPoly d basisZero = d := by
  have hd (j : ℤ) : value basisZero j = delta j := by simp [value, basisZero, delta]
  funext i
  rw [mulPoly_apply, convolution]
  simp_rw [hd]
  exact (convolve_delta d i.val).trans (value_index d i)

/-- A nonzero coefficient modulo q suffices to translate by multiples of q. -/
theorem coefficient_image (d : Poly) (j : Index) {q : ℤ} (hq : q ∣ 2^32)
    (hi : d j % q ≠ 0) (z : Poly) :
    ∃ u, Congr (mulPoly d u) (q • z) :=
  realize (fun y => mul_rot d y 1) hq basisZero j (by rw [mul_basis]; exact hi) z

/-- A pair of stock digit polynomials sharing a mask has absolute coefficient at most 64. -/
theorem pair_image (d : Poly) (j : Index) (hj : d j ≠ 0) (hb : |d j| ≤ 64) (z : Poly) :
    ∃ u, Congr (mulPoly d u) ((128:ℤ) • z) := by
  exact coefficient_image d j (by decide) (by have := abs_le.mp hb; omega) z

/-- A single unit coefficient suffices to lift all even target polynomials. -/
theorem secret_image (s : Poly) (j : Index) (hj : |s j| = 1) (z : Poly) :
    ∃ u, Congr (mulPoly s u) ((2:ℤ) • z) := by
  exact realize (fun y => mul_rot s y 1) (show (2:ℤ) ∣ 2^32 by decide)
    basisZero j (by
      rw [mul_basis]
      by_cases h : 0 ≤ s j
      · rw [abs_of_nonneg h] at hj
        omega
      · rw [abs_of_neg (not_le.mp h)] at hj
        omega) z

def shiftDiff (r : ℤ) : AddMonoid.End Poly := rot r - 1

theorem shiftDiff_apply (r : ℤ) (x : Poly) : shiftDiff r x = rot r x - x := rfl

theorem Congr.shifted {x y : Poly} {q : ℤ} (h : Congr x y q) (r : ℤ) :
    Congr (shiftDiff r x) (shiftDiff r y) q := fun i => (h.rotated r i).sub (h i)

private theorem shift_image (r : ℤ) (hr : r % 2048 ≠ 0) (z : Poly) :
    ∃ x, Congr (shiftDiff r x) ((2:ℤ) • z) := by
  by_cases hh : r % 2048 = 1024
  · refine ⟨-z, ?_⟩
    rw [shiftDiff_apply, rot_half _ _ hh, neg_neg, sub_neg_eq_add, two_smul]
    exact fun _ => Int.ModEq.refl _
  apply realize (fun y => ?_) (by decide) basisZero 0
  · have hp : position (-r) ≠ 0 := by
      intro he
      have hm := congrArg Fin.val he
      simp only [Fin.val_zero, position] at hm
      omega
    simp [shiftDiff_apply, rot_apply, value, basisZero, hp]
  · rw [shiftDiff_apply, shiftDiff_apply, map_sub, rot_rot, rot_rot, add_comm r]

/-- One digit nonzero modulo four gives translations by eight. -/
theorem mask_image_fine (d : Poly) (j : Index) (hj : d j % 4 ≠ 0)
    (r : ℤ) (hr : r % 2048 ≠ 0) (z : Poly) :
    ∃ u, Congr (shiftDiff r (mulPoly d u)) ((8:ℤ) • z) := by
  obtain ⟨x, hx⟩ := shift_image r hr z
  obtain ⟨u, hu⟩ := realize (fun y => mul_rot d y 1) (show (4:ℤ) ∣ 2^32 by decide)
    basisZero j (by rw [mul_basis]; exact hj) x
  refine ⟨u, fun i => ((hu.shifted r) i).trans ?_⟩
  rw [map_zsmul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h := (hx i).mul_left 4
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc] at h
  exact h


/-- In the ring modulo 2^32 the image contains all multiples of 128.
The constant accounts for a possible factor of 64 from the digit
polynomial and a factor of 2 from the rotation difference. -/
theorem mask_image (d : Poly) (j : Index) (hj : d j ≠ 0) (hb : |d j| ≤ 32)
    (r : ℤ) (hr : r % 2048 ≠ 0) (z : Poly) :
    ∃ u, Congr (shiftDiff r (mulPoly d u)) ((128:ℤ) • z) := by
  obtain ⟨x, hx⟩ := shift_image r hr z
  obtain ⟨u, hu⟩ := realize (fun y => mul_rot d y 1) (show (64:ℤ) ∣ 2^32 by decide)
    basisZero j (by rw [mul_basis]; have := abs_le.mp hb; omega) x
  refine ⟨u, fun i => ((hu.shifted r) i).trans ?_⟩
  rw [map_zsmul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h := (hx i).mul_left 64
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc] at h
  exact h

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

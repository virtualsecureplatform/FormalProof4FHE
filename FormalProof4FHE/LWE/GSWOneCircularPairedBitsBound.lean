import FormalProof4FHE.LWE.GSWOneCircularPairedAverageSecurity

/-! # A binary comparison for the whole projected vector -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedBits

open GSWSelfKey Prediction GSWSampling Security
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open LeftoverHash (binarySubsetSum)
open PairedAverage (linked baseline Light Controlled controlled)

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "K" => Bits n
local notation "Seed" => Fin n → G
local notation "Profile" => Bits n → (Fin n → G) → G → ℝ
local notation "B" => ZMod 2
local notation "Q" => Fin n → ZMod 2
local notation "BitTest" => Bits n → (Fin n → ZMod 2) → ZMod 2 → ℝ
local notation "half" k:arg => (1 / 2 : ℝ)^k

/-! ## Removing carries in a binary projection -/

theorem shifted (F : G → ℝ) (a : G) : (𝔼 w, F (a+w)) = 𝔼 w, F w :=
  Fintype.expect_equiv (Equiv.addLeft a) _ F fun _ ↦ rfl

theorem reduce_pair (F : G → ℝ) (m l : ℕ) (r : G) :
    (𝔼 w, F ((l+2*m) • r + 2 • w)) = 𝔼 w, F (l • r + 2 • w) := by
  rw [← shifted (fun w ↦ F (l • r + 2 • w)) (m • r)]
  simp only [add_nsmul,mul_smul,smul_add,add_assoc]

/-- The even part is absorbed into the independent high digits. -/
theorem reduce (F : G → ℝ) (c : ℕ) :
    (𝔼 r, 𝔼 w, F (c • r + 2 • w)) =
      if c % 2 = 0 then 𝔼 w, F (2 • w) else 𝔼 r, F r := by
  by_cases h : c % 2 = 0
  · have he (r : G) : (𝔼 w, F (c • r + 2 • w)) = 𝔼 w, F (2 • w) := by
      simpa only [show 0+2*(c/2) = c by omega,zero_smul,zero_add] using reduce_pair F (c/2) 0 r
    simp only [h,ite_true,he,Finset.expect_const Finset.univ_nonempty]
  have he (r : G) : (𝔼 w, F (c • r + 2 • w)) = 𝔼 w, F (r + 2 • w) := by
    simpa only [show 1+2*(c/2) = c by omega,one_smul] using reduce_pair F (c/2) 1 r
  simp only [he,h,ite_false]
  rw [Finset.expect_comm]
  have ht (w : G) : (𝔼 r, F (r + 2 • w)) = 𝔼 r, F r :=
    Fintype.expect_equiv (Equiv.addRight (2 • w)) _ _ fun _ ↦ rfl
  simp only [ht,Finset.expect_const Finset.univ_nonempty]

def overlap (x : Q) (s : K) : ℕ := ∑ j, if s j then (x j).val else 0

theorem parity (x : Q) (s : K) (b : B) :
    (overlap x s + b.val) % 2 = 0 ↔ b = binarySubsetSum x s := by
  have hc : (overlap x s : B) = binarySubsetSum x s := by
    simp [overlap,binarySubsetSum,Nat.cast_ite]
  rw [← hc,← ZMod.val_injective 2 |>.eq_iff,ZMod.val_natCast]
  have hb := b.val_lt
  omega

def shift (x : Q) (r : G) : Seed := fun j ↦ (x j).val • r

omit [Fintype G] in
theorem shift_hash (X : Seed) (x : Q) (r : G) (s : K) :
    binarySubsetSum (X + shift x r) s =
      binarySubsetSum X s + overlap x s • r := by
  simp only [binarySubsetSum,overlap,Finset.sum_smul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases h : s j <;> simp [shift]

/-! ## From one binary test to adjacent projection distributions -/

/-- At stage i a fresh multiple of 2^i is added to the projection. -/
noncomputable def stage (J : Profile) (i : ℕ) (s : K) :=
  𝔼 X, 𝔼 w, J s X (binarySubsetSum X s + (2^i : ℕ) • w)

noncomputable def draw (J : Profile) (i : ℕ) (s : K) (x : Q) (b : B)
    (T : Seed) (r w : G) :=
  J s (T - shift x ((2^i : ℕ) • r))
    (binarySubsetSum T s + (2^i : ℕ) • (b.val • r + 2 • w))

noncomputable def digit (J : Profile) (i : ℕ) : BitTest :=
  fun s x b ↦ 𝔼 r, 𝔼 T, 𝔼 w, draw J i s x b T r w

omit [Fintype G] in
theorem move (J : Profile) (i : ℕ) (s : K) (x : Q) (b : B) (X : Seed) (r w : G) :
    draw J i s x b (X + shift x ((2^i : ℕ) • r)) r w =
      J s X (binarySubsetSum X s + (2^i : ℕ) • ((overlap x s + b.val) • r + 2 • w)) := by
  rw [draw,add_sub_cancel_right,shift_hash,add_nsmul,smul_add,smul_add,smul_add,
    smul_comm (overlap x s) (2^i : ℕ)]
  simp only [add_assoc]

theorem rearrange (J : Profile) (i : ℕ) (s : K) (x : Q) (b : B) :
    digit J i s x b = 𝔼 X, 𝔼 r, 𝔼 w,
      J s X (binarySubsetSum X s + (2^i : ℕ) • ((overlap x s + b.val) • r + 2 • w)) := by
  rw [digit,Finset.expect_comm (f := fun X r ↦ 𝔼 w,
    J s X (binarySubsetSum X s + (2^i : ℕ) • ((overlap x s + b.val) • r + 2 • w)))]
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  symm
  refine Fintype.expect_equiv (Equiv.addRight (shift x ((2^i : ℕ) • r))) _ _ fun X ↦ ?_
  exact Finset.expect_congr rfl fun w _ ↦ (move J i s x b X r w).symm

theorem digit_eq (J : Profile) (i : ℕ) (s : K) (x : Q) (b : B) :
    digit J i s x b =
      if b = binarySubsetSum x s then stage J (i+1) s else stage J i s := by
  rw [rearrange]
  have he (X : Seed) :=
    reduce (fun w ↦ J s X (binarySubsetSum X s + (2^i : ℕ) • w)) (overlap x s + b.val)
  by_cases hb : b = binarySubsetSum x s
  · rw [ite_eq_left hb,stage]
    refine Finset.expect_congr rfl fun X _ ↦ ?_
    simpa only [ite_eq_left ((parity x s b).mpr hb),pow_succ,mul_smul] using he X
  rw [ite_eq_right hb,stage]
  refine Finset.expect_congr rfl fun X _ ↦ ?_
  simpa only [ite_eq_right (mt (parity x s b).mp hb)] using he X

/-! ## One binary comparison for all modulus digits -/

theorem start (J : Profile) (s : K) :
    stage J 0 s = 𝔼 X, 𝔼 w, J s X w := by
  simp only [stage,pow_zero,one_smul]
  exact Finset.expect_congr rfl fun X _ ↦ shifted _ _

theorem finish (J : Profile) (L : ℕ) (hL : ∀ w : G, (2^L : ℕ) • w = 0) (s : K) :
    stage J L s = 𝔼 X, J s X (binarySubsetSum X s) := by
  simp only [stage,hL,add_zero,Finset.expect_const Finset.univ_nonempty]

theorem pair (a : B) (u v : ℝ) :
    (𝔼 b : B, if b = a then u else v) = (u + v) / 2 := by
  have he (b : B) : (if b = a then u else v) = (if b = a then u-v else 0) + v := by
    split <;> simp
  rw [Fintype.expect_eq_sum_div_card]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem digit_gap (J : Profile) (i : ℕ) :
    2 * (linked (digit J i) - baseline (digit J i)) =
      (𝔼 s, stage J (i+1) s) - 𝔼 s, stage J i s := by
  simp only [linked,baseline,digit_eq,ite_true,pair,Finset.expect_const Finset.univ_nonempty]
  rw [← Finset.expect_div,Finset.expect_add_distrib]
  ring

noncomputable def total (J : Profile) (L : ℕ) : BitTest :=
  fun s x b ↦ ∑ i ∈ Finset.range L, digit J i s x b

theorem telescope (J : Profile) (L : ℕ) (hL : ∀ w : G, (2^L : ℕ) • w = 0) :
    linked J - baseline J = 2 * (linked (total J L) - baseline (total J L)) := by
  have h : linked (total J L) - baseline (total J L) =
      ∑ i ∈ Finset.range L, (linked (digit J i) - baseline (digit J i)) := by
    simp only [linked,baseline,total,Finset.expect_sum_comm,Finset.sum_sub_distrib]
  rw [h,Finset.mul_sum]
  simp_rw [digit_gap]
  rw [Finset.sum_range_sub (fun i ↦ 𝔼 s, stage J i s)]
  simp only [finish J L hL,start,linked,baseline]

/-! ## An absolute error estimate on independent inputs -/

/-- Uniform absolute error, with no forced relation between any inputs. -/
noncomputable def error (F R : BitTest) :=
  𝔼 s, 𝔼 x, 𝔼 b, |F s x b - R s x b|

theorem binary (a : B) (f : B → ℝ) :
    |f a - 𝔼 b, f b| ≤ 𝔼 b, |f b| := by
  let sign := fun b : B ↦ (if b = a then (2:ℝ) else 0) - 1
  have h : f a - (𝔼 b, f b) = 𝔼 b, sign b * f b := by
    simp only [sign,sub_mul,one_mul,Finset.expect_sub_distrib,ite_mul,zero_mul]
    apply congrArg (· - 𝔼 b, f b)
    rw [Fintype.expect_eq_sum_div_card]
    simp [ZMod.card]
  rw [h]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun b _ ↦ ?_)
  rw [abs_mul]
  have hs : |sign b| = 1 := by unfold sign; split <;> norm_num
  rw [hs,one_mul]

theorem contrast (F : BitTest) :
    |linked F - baseline F| ≤ 𝔼 s, 𝔼 x, 𝔼 b, |F s x b| := by
  simp only [linked,baseline,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  exact (Finset.abs_expect_le _ _).trans
    (Finset.expect_le_expect fun x _ ↦ binary _ _)

theorem stable (F R : BitTest) :
    |(linked F - baseline F) - (linked R - baseline R)| ≤ error F R := by
  have h := contrast (fun s x b ↦ F s x b - R s x b)
  simp only [linked,baseline,Finset.expect_sub_distrib] at h
  unfold linked baseline error
  rwa [sub_sub_sub_comm]

theorem close {k : ℕ} (F R : BitTest) (hr : Controlled k R) :
    |linked F - baseline F| ≤ error F R + half k := by
  rw [← sub_zero (linked F - baseline F)]
  exact (abs_sub_le _ (linked R - baseline R) 0).trans
    (add_le_add (stable F R) (by rw [sub_zero]; exact controlled hr))

theorem estimate {k : ℕ} (J : Profile) (L : ℕ) (hL : ∀ w : G, (2^L : ℕ) • w = 0)
    (R : BitTest) (hr : Controlled k R) :
    |linked J - baseline J| ≤ 2 * (error (total J L) R + half k) := by
  rw [telescope J L hL,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (close _ _ hr) (by norm_num)

end FormalProof4FHE.LWE.GSWOneCircular.PairedBits

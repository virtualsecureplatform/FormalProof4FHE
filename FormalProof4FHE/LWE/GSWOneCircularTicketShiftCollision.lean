import FormalProof4FHE.LWE.GSWOneCircularTicketShiftBound

/-! # Response collisions for two distinct subsets of interval errors -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TicketShift
open UniformInterval Finset
open Function (update)
open LeftoverHash (binarySubsetSum binarySubsetSum_eq_head_add)
open NativeColumn (update_mean)
open IntervalCover (errors)

section

variable {q r m : ℕ} [NeZero q]
local notation "G" => ZMod q
local notation "T" => Fin (2*r+1)
local notation "u" => value q r
local notation "D" => ((2:ℝ)*r+1)
local notation "E" => Fin m → Fin (2*r+1)
local notation "Bits" => Fin m → Bool

/-! ## Shifting a difference with two independent coordinates -/

/-- Averaging over the second ticket makes the cost of moving the first
ticket smaller by another factor equal to the interval length. -/
theorem two (f : T → G) (hf : Function.Injective f) (d : ℤ) :
    |(𝔼 i : T, 𝔼 j, hit (u i + f j) (d:G)) -
      𝔼 i : T, 𝔼 j, hit (u i + f j) 0| ≤ d.natAbs / D^2 := by
  let test (x : G) := 𝔼 j, hit (x+f j) 0
  have ht (x : G) : test x ∈ Set.Icc 0 (1/D) := by
    refine ⟨expect_nonneg (fun _ _ ↦ (hit_range _ _).1),?_⟩
    exact hit_le (fun j ↦ x+f j) (fun _ _ h ↦ hf (add_left_cancel h)) 0
  have hs := shift (r := r) test ht (-d)
  have he (i j : T) : hit (u i + (-d:G) + f j) 0 = hit (u i + f j) (d:G) := by
    rw [add_right_comm,← sub_eq_add_neg]
    simp [hit,sub_eq_zero]
  simp only [test,Int.cast_neg,he,Int.natAbs_neg] at hs
  exact hs.trans_eq (by field_simp)

def diff (q : ℕ) [NeZero q] (x y : Bits) (e : E) : ZMod q :=
  binarySubsetSum (errors r e) x - binarySubsetSum (errors r e) y

def middle (r : ℕ) : Fin (2*r+1) := ⟨r,by omega⟩

theorem change (x y : Bits) (e : E) (i : Fin m) (a : T) :
    diff q x y (update e i a) =
      ((if x i then u a else 0) - (if y i then u a else 0)) +
      diff q x y (update e i (middle r)) := by
  have hx (b : Bits) : binarySubsetSum (errors (q := q) r (update e i a)) b =
      (if b i then u a else 0) +
        binarySubsetSum (errors r (update e i (middle r))) b := by
    rw [binarySubsetSum_eq_head_add _ b i,binarySubsetSum_eq_head_add
      (errors r (update e i (middle r))) b i]
    have hm : u (middle r) = 0 := sub_self _
    simp only [errors,Function.update_self,hm,ite_self,zero_add]
    refine congrArg _ (sum_congr rfl fun j hj ↦ ?_)
    rw [Function.update_of_ne (ne_of_mem_erase hj),Function.update_of_ne (ne_of_mem_erase hj)]
  rw [diff,hx,hx,diff]
  abel

theorem inject_change (hq : 2*r+1 ≤ q) (x y : Bits) (e : E)
    (i : Fin m) (h : x i ≠ y i) :
    Function.Injective (fun a ↦ diff q x y (update e i a)) := by
  intro a b hab
  simp only [change x y e i a,change x y e i b,add_left_inj] at hab
  apply inject hq
  cases hx : x i <;> cases hy : y i <;> simp_all

/-! ## The point probability when the first selector contains an extra index -/

theorem at_one (x y : Bits) (i : Fin m) (hx : x i = true) (hy : y i = false)
    (hs : ∀ j, j ≠ i → x j = y j) (e : E) :
    diff q x y e = u (e i) := by
  rw [diff,binarySubsetSum_eq_head_add _ x i,binarySubsetSum_eq_head_add _ y i]
  have he (a : Fin m → G) :
      (∑ j ∈ univ.erase i, if x j then a j else 0) =
      ∑ j ∈ univ.erase i, if y j then a j else 0 := by
    exact sum_congr rfl fun j hj ↦ by rw [hs j (ne_of_mem_erase hj)]
  rw [he]
  simp [hx,hy,errors]

theorem at_two (hq : 2*r+1 ≤ q) (x y : Bits)
    (i j : Fin m) (hji : j ≠ i) (hx : x i = true) (hy : y i = false)
    (hj : x j ≠ y j) (d : ℤ) :
    |(𝔼 e : E, hit (diff q x y e) (d:G)) - 𝔼 e : E, hit (diff q x y e) 0| ≤
      d.natAbs / D^2 := by
  let f (e : E) (b : T) := diff q x y (update (update e i (middle r)) j b)
  have he (z : G) : (𝔼 e : E, hit (diff q x y e) z) =
      𝔼 e, 𝔼 a : T, 𝔼 b, hit (u a + f e b) z := by
    rw [← update_mean i,← update_mean j]
    refine expect_congr rfl fun e _ ↦ ?_
    rw [expect_comm]
    refine expect_congr rfl fun a _ ↦ expect_congr rfl fun b _ ↦ ?_
    rw [change x y (update e j b) i a,Function.update_comm hji]
    simp [f,hx,hy]
  rw [he,he,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun e _ ↦ ?_)
  exact two _ (inject_change hq x y _ j hj) d

theorem left (hq : 2*r+1 ≤ q) (x y : Bits) (i : Fin m)
    (hx : x i = true) (hy : y i = false) (d : ℤ) (hd : d.natAbs ≤ r) :
    |(𝔼 e : E, hit (diff q x y e) (d:G)) - 𝔼 e : E, hit (diff q x y e) 0| ≤
      d.natAbs / D^2 := by
  by_cases h : ∀ j, j ≠ i → x j = y j
  · have he (z : ℤ) (hz : z.natAbs ≤ r) :
        (𝔼 e : E, hit (diff q x y e) (z:G)) = 1/D := by
      rw [← update_mean i]
      simp only [at_one x y i hx hy h,Function.update_self,hit_value hq z hz,
        expect_const univ_nonempty]
    have hz := he 0 (by simp)
    rw [Int.cast_zero] at hz
    rw [he d hd,hz,sub_self,abs_zero]
    positivity
  push Not at h
  obtain ⟨j,hji,hj⟩ := h
  exact at_two hq x y i j hji hx hy hj d

/-! ## Two distinct selectors with arbitrary small offsets -/

theorem shifted (hq : 2*r+1 ≤ q) {x y : Bits} (h : x ≠ y) (d : ℤ) (hd : d.natAbs ≤ r) :
    |(𝔼 e : E, hit (diff q x y e) (d:G)) - 𝔼 e : E, hit (diff q x y e) 0| ≤
      d.natAbs / D^2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  cases hx : x i <;> cases hy : y i
  · simp [hx,hy] at hi
  · have hh := left hq y x i hy hx (-d) (by simpa using hd)
    have he (e : E) : diff q y x e = -diff q x y e := (neg_sub _ _).symm
    simpa only [he,hit,Int.cast_neg,neg_inj,neg_eq_zero,Int.natAbs_neg] using hh
  · exact left hq x y i hx hy d hd
  · simp [hx,hy] at hi

def label (q : ℕ) [NeZero q] (e : E) (x : Bits) : ZMod q :=
  binarySubsetSum (errors r e) x

theorem collision (hq : 2*r+1 ≤ q) {x y : Bits} (h : x ≠ y) (a b : ℤ)
    (hd : (b-a).natAbs ≤ r) :
    |(𝔼 e : E, hit (label q e x + a) (label q e y + b)) -
      𝔼 e : E, hit (label q e x) (label q e y)| ≤ (b-a).natAbs / D^2 := by
  have hh := shifted hq h (b-a) hd
  have he (e : E) : hit (diff q x y e) ((↑(b-a):G)) =
      hit (label q e x + a) (label q e y + b) := by
    unfold hit diff label
    apply if_congr _ rfl rfl
    rw [Int.cast_sub,sub_eq_sub_iff_add_eq_add,add_comm (b:G)]
  have hz (e : E) : hit (diff q x y e) 0 = hit (label q e x) (label q e y) := by
    unfold hit diff label
    exact if_congr sub_eq_zero rfl rfl
  simpa only [he,hz] using hh

end

end FormalProof4FHE.LWE.GSWOneCircular.TicketShift

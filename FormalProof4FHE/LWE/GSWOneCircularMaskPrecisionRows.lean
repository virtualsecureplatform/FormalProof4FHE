import FormalProof4FHE.LWE.GSWOneCircularMaskPrecisionAverage

/-! # Integrating out unread mask bits one at a time -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskPrecision
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open NativePublic (run bump)
open NativeHalf (after applyStep)
open NativeBias (uniform_average iid_average)

/-! ## Switching one unread mask bit -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Q" => ZMod q

theorem xor_add (i x : ℕ) (h : x.testBit i = false) : x ^^^ 2^i = x + 2^i := by
  induction i generalizing x with
  | zero =>
    have hb := Nat.testBit_xor x (2^0) 0
    rw [Nat.testBit_two_pow,h,Nat.testBit_zero] at hb
    simp only [pow_zero,decide_true,Bool.false_xor,decide_eq_true_eq] at hb
    have hd : (x ^^^ 1) / 2 = x / 2 := by rw [Nat.xor_div_two]; simp
    rw [Nat.testBit_zero,decide_eq_false_iff_not] at h
    rw [pow_zero]
    omega
  | succ i ih =>
    rw [Nat.testBit_succ] at h
    have hb := Nat.testBit_xor x (2^(i+1)) 0
    rw [Nat.testBit_two_pow,Nat.testBit_zero,Nat.testBit_zero] at hb
    simp only [Nat.succ_ne_zero,decide_false,Bool.xor_false] at hb
    have hd : (x ^^^ 2^(i+1)) / 2 = x/2 + 2^i := by
      rw [Nat.xor_div_two,pow_succ,Nat.mul_div_cancel _ (by decide),ih _ h]
    have hm := (decide_eq_decide.mp hb)
    rw [pow_succ] at hd hm ⊢
    omega

def flip (a : ℕ) (x : Q) : Q := ((x.val ^^^ 2^a : ℕ) : Q)

theorem flip_val (hq : q = 2^w) {a : ℕ} (ha : a < w) (x : Q) :
    (flip a x).val = x.val ^^^ 2^a := by
  apply ZMod.val_natCast_of_lt
  exact (Nat.xor_lt_two_pow (x.val_lt.trans_eq hq) (Nat.pow_lt_pow_right (by decide) ha)).trans_eq
    hq.symm

theorem flip_add {a : ℕ} {x : Q} (hx : x.val.testBit a = false) :
    flip a x = x + 2^a := by
  simp only [flip,xor_add _ _ hx,Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_pow,Nat.cast_ofNat]

theorem flip_bit (hq : q = 2^w) {a : ℕ} (ha : a < w) (x : Q) (i : ℕ) :
    (flip a x).val.testBit i = (x.val.testBit i ^^ decide (a = i)) := by
  rw [flip_val hq ha,Nat.testBit_xor,Nat.testBit_two_pow]

theorem flip_inv (hq : q = 2^w) {a : ℕ} (ha : a < w) (x : Q) :
    flip a (flip a x) = x := by
  apply ZMod.val_injective
  rw [flip_val hq ha,flip_val hq ha,Nat.xor_assoc,Nat.xor_self,
    Nat.xor_zero]

end

/-! ## Reversible changes to a set of rows -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Rows" => Finset (Fin n)

def changeRows (j : Pos) (a : ℕ) (U : Rows) (A : Mask) : Mask :=
  Matrix.of fun i l ↦ if i ∈ U ∧ l = j then flip a (A i l) else A i l

omit [NeZero q] in
theorem at_row (j : Pos) (a : ℕ) (U : Rows) (A : Mask) (i : Fin n) (hi : i ∈ U) :
    changeRows j a U A i j = flip a (A i j) := by simp [changeRows,hi]

omit [NeZero q] in
theorem elsewhere (j : Pos) (a : ℕ) (U : Rows) (A : Mask) {i : Fin n} {l : Pos}
    (h : ¬(i ∈ U ∧ l = j)) : changeRows j a U A i l = A i l := ite_eq_right h

theorem undo (hq : q = 2^w) {a : ℕ} (ha : a < w) (j : Pos) (U : Rows) :
    Function.Involutive (changeRows (q := q) j a U) := by
  intro A
  ext i l
  by_cases h : i ∈ U ∧ l = j
  · simp only [changeRows,Matrix.of_apply,ite_eq_left h,flip_inv hq ha]
  simp only [changeRows,Matrix.of_apply,ite_eq_right h]

omit [NeZero q] in
theorem commute (j : Pos) (a : ℕ) (U V : Rows) (A : Mask) :
    changeRows j a U (changeRows j a V A) = changeRows j a V (changeRows j a U A) := by
  ext i l
  simp only [changeRows,Matrix.of_apply]
  split_ifs <;> rfl

end

/-! ## Averaging out one unobserved bit of a uniform mask -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Rows" => Finset (Fin n)

def erase (j : Pos) (a : ℕ) (i : Fin n) (A : Mask) :=
  if (A i j).val.testBit a then changeRows j a {i} A else A

omit [NeZero q] in
theorem erase_other (j : Pos) (a : ℕ) {i r : Fin n} (h : i ≠ r) (A : Mask) :
    erase j a i A r j = A r j := by
  simp only [erase]
  split
  · exact elsewhere _ _ _ _ (by simp [Ne.symm h])
  rfl

omit [NeZero q] in
theorem erase_commute (j : Pos) (a : ℕ) {i r : Fin n} (h : i ≠ r) (A : Mask) :
    erase j a i (changeRows j a {r} A) = changeRows j a {r} (erase j a i A) := by
  have he : changeRows j a {r} A i j = A i j := elsewhere _ _ _ _ (by simp [h])
  simp only [erase,he]
  split
  · exact commute _ _ _ _ _
  rfl

local notation "Fn" => Matrix (Fin n) (Fin m) (ZMod q) → ℕ → ℝ

/-- At a currently zero bit, switching one row advances the test by one. -/
def Free (j : Pos) (a : ℕ) (i : Fin n) (G : Fn) : Prop :=
  ∀ A, (A i j).val.testBit a = false → ∀ x, G (changeRows j a {i} A) x = G A (x+1)

omit [NeZero q] in
theorem Free.erase {j : Pos} {a : ℕ} {i r : Fin n} {G : Fn}
    (h : Free j a r G) (hr : i ≠ r) :
    Free j a r (fun A ↦ G (MaskPrecision.erase j a i A)) := by
  intro A hA x
  simp only [erase_commute j a hr]
  exact h _ (by rw [erase_other j a hr,hA]) _

theorem Free.mean (hq : q = 2^w) {j : Pos} {a : ℕ} (ha : a < w) {i : Fin n} {G : Fn}
    (h : Free j a i G) (x : ℕ) :
    (𝔼 A, G A x) = ((𝔼 A, G (MaskPrecision.erase j a i A) x) +
      𝔼 A, G (MaskPrecision.erase j a i A) (x+1)) / 2 := by
  have hu := undo (n := n) hq ha j {i}
  have he : (𝔼 A, G (changeRows j a {i} A) x) = 𝔼 A, G A x :=
    Fintype.expect_equiv (Equiv.ofBijective _ hu.bijective) _ _ fun _ ↦ rfl
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
  conv_lhs => rhs; rw [← he]
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  cases hb : (A i j).val.testBit a with
  | false => simp only [MaskPrecision.erase,hb,Bool.false_eq_true,ite_false,h A hb x]
  | true =>
    have hh := h (changeRows j a {i} A) (by simp [at_row,flip_bit hq ha,hb]) x
    rw [hu A] at hh
    simp only [MaskPrecision.erase,hb,ite_true,hh,add_comm]

theorem smoothing (hq : q = 2^w) {j : Pos} {a T : ℕ} (ha : a < w)
    (S : Rows) (G : Fn) (hg : ∀ A, OddShift T (G A)) (hb : ∀ A x, |G A x| ≤ 1)
    (hf : ∀ i ∈ S, Free j a i G) :
    ∃ f, OddShift T f ∧ (∀ x, |f x| ≤ 1) ∧ ∀ x, (𝔼 A, G A x) = smooth S.card f x := by
  induction S using Finset.induction_on generalizing G with
  | empty =>
    refine ⟨fun x ↦ 𝔼 A, G A x,?_,?_,?_⟩
    · intro x
      simp only [fun A ↦ hg A x,Finset.expect_neg_distrib]
    · intro x
      exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
        (fun A _ ↦ hb A x))
    · simp [smooth]
  | @insert i S hi ih =>
    let H := fun A ↦ G (erase j a i A)
    have hh (r : Fin n) (hr : r ∈ S) : Free j a r H := by
      exact (hf r (Finset.mem_insert_of_mem hr)).erase (by rintro rfl; contradiction)
    obtain ⟨f,ho,hu,he⟩ := ih H (fun _ ↦ hg _) (fun _ ↦ hb _) hh
    refine ⟨f,ho,hu,fun x ↦ ?_⟩
    rw [(hf i (Finset.mem_insert_self _ _)).mean hq ha,Finset.card_insert_of_notMem hi,
      smooth,← he,← he]

theorem cancellation (hq : q = 2^w) {j : Pos} {a T k : ℕ} (ha : a < w)
    (ht : 0 < T) (S : Rows) (hs : k*(4*T^2) ≤ S.card)
    (G : Fn) (hg : ∀ A, OddShift T (G A)) (hb : ∀ A x, |G A x| ≤ 1)
    (hf : ∀ i ∈ S, Free j a i G) (x : ℕ) :
    |𝔼 A, G A x| ≤ (1/2:ℝ)^k := by
  obtain ⟨f,ho,hu,he⟩ := smoothing hq ha S G hg hb hf
  rw [he]
  exact decay ht ho hu hs _

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskPrecision

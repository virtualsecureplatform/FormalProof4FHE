module
public import FormalProof4FHE.TFHE.PBSLevelSevenTree
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSeven
open Double Triple.Dormant Transcript Harmonic
open scoped Classical

def boxW : ℕ := 36
def stepBoxPlus (m : ℕ) : ℕ := m + (m <<< 32) + (m >>> 32) + (m <<< (32 * boxW))
def stepBoxMinus (m : ℕ) : ℕ := m + (m >>> 32) + (m <<< 32) + (m >>> (32 * boxW))

def iterNat (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => f (iterNat f k x)

def initBox : ℕ := 1 <<< (32 * (boxW * 10 + 18))
def boxBal8 : ℕ := iterNat stepBoxPlus 8 (iterNat stepBoxMinus 8 initBox)
def getBox (m u v : ℕ) : ℕ := (m >>> (32 * (boxW * v + u))) &&& ((1 <<< 32) - 1)

def inBox (w : Pos) : Bool :=
  (decide (w.1.val ≤ 16) || decide (112 ≤ w.1.val)) &&
  (decide (w.2.val ≤ 8) || decide (120 ≤ w.2.val))

def embedBox (m : ℕ) (x y : C) : ℕ :=
  if x.val ≤ 16 then
    if y.val ≤ 8 then getBox m (18 + x.val) (10 + y.val)
    else if 120 ≤ y.val then getBox m (18 + x.val) (y.val - 118) else 0
  else if 112 ≤ x.val then
    if y.val ≤ 8 then getBox m (x.val - 110) (10 + y.val)
    else if 120 ≤ y.val then getBox m (x.val - 110) (y.val - 118) else 0
  else 0

def agreesBox (m p : ℕ) (a : C) : Prop :=
  ∀ x y : C, embedBox p x y =
    embedBox m x (y - a) + embedBox m (x - a) y + embedBox m x y + embedBox m (x + a) y

def nearX (x : C) : Bool := decide (x.val ≤ 17) || decide (111 ≤ x.val)
def nearY (y : C) : Bool := decide (y.val ≤ 9) || decide (119 ≤ y.val)

theorem far_x_bounds : ∀ x : C, nearX x = false →
    (17 ≤ x.val ∧ x.val ≤ 111) ∧
    (17 ≤ (x - 1).val ∧ (x - 1).val ≤ 111) ∧
    (17 ≤ (x - (-1)).val ∧ (x - (-1)).val ≤ 111) ∧
    (17 ≤ (x + 1).val ∧ (x + 1).val ≤ 111) ∧
    (17 ≤ (x + (-1)).val ∧ (x + (-1)).val ≤ 111) := by
  decide +kernel

theorem far_y_bounds : ∀ y : C, nearY y = false →
    (9 ≤ y.val ∧ y.val ≤ 119) ∧
    (9 ≤ (y - 1).val ∧ (y - 1).val ≤ 119) ∧
    (9 ≤ (y - (-1)).val ∧ (y - (-1)).val ≤ 119) := by
  decide +kernel

theorem embedBox_far_x (m : ℕ) (x y : C) {a : C} (hx : nearX x = false)
    (ha : a = (1 : C) ∨ a = (-1 : C)) :
    embedBox m x y = 0 ∧ embedBox m (x - a) y = 0 ∧ embedBox m (x + a) y = 0 := by
  obtain ⟨h0, hs1, hsn, ha1, han⟩ := far_x_bounds x hx
  have hz (w : C) (hw : 17 ≤ w.val ∧ w.val ≤ 111) : embedBox m w y = 0 := by
    unfold embedBox
    simp [show ¬ w.val ≤ 16 by omega, show ¬ 112 ≤ w.val by omega]
  rcases ha with rfl | rfl
  · exact ⟨hz x h0, hz (x - 1) hs1, hz (x + 1) ha1⟩
  · exact ⟨hz x h0, hz (x - (-1)) hsn, hz (x + (-1)) han⟩

theorem embedBox_far_y (m : ℕ) (x y : C) {a : C} (hy : nearY y = false)
    (ha : a = (1 : C) ∨ a = (-1 : C)) :
    embedBox m x y = 0 ∧ embedBox m x (y - a) = 0 := by
  obtain ⟨h0, hs1, hsn⟩ := far_y_bounds y hy
  have hz (w : C) (hw : 9 ≤ w.val ∧ w.val ≤ 119) : embedBox m x w = 0 := by
    unfold embedBox
    by_cases h1 : x.val ≤ 16
    · simp [h1, show ¬ w.val ≤ 8 by omega, show ¬ 120 ≤ w.val by omega]
    · by_cases h2 : 112 ≤ x.val
      · simp [h1, h2, show ¬ w.val ≤ 8 by omega, show ¬ 120 ≤ w.val by omega]
      · simp [h1, h2]
  rcases ha with rfl | rfl
  · exact ⟨hz y h0, hz (y - 1) hs1⟩
  · exact ⟨hz y h0, hz (y - (-1)) hsn⟩

def nearListX : List C := (List.finRange 128).filter nearX
def nearListY : List C := (List.finRange 128).filter nearY

def checkBoxStep (m p : ℕ) (a : C) : Bool :=
  nearListX.all fun x => nearListY.all fun y =>
    embedBox p x y ==
      embedBox m x (y - a) + embedBox m (x - a) y + embedBox m x y + embedBox m (x + a) y

theorem agreesBox_of_check {m p : ℕ} {a : C} (ha : a = 1 ∨ a = -1)
    (hc : checkBoxStep m p a = true) : agreesBox m p a := by
  intro x y
  cases hx : nearX x
  · obtain ⟨h1, h2, h3⟩ := embedBox_far_x m x y hx ha
    obtain ⟨h4, _, _⟩ := embedBox_far_x p x y hx ha
    obtain ⟨h5, _, _⟩ := embedBox_far_x m x (y - a) hx ha
    omega
  · cases hy : nearY y
    · obtain ⟨h1, h2⟩ := embedBox_far_y m x y hy ha
      obtain ⟨h3, _⟩ := embedBox_far_y p x y hy ha
      obtain ⟨h4, _⟩ := embedBox_far_y m (x - a) y hy ha
      obtain ⟨h5, _⟩ := embedBox_far_y m (x + a) y hy ha
      omega
    · have hmx : x ∈ nearListX := List.mem_filter.mpr ⟨List.mem_finRange x, hx⟩
      have hmy : y ∈ nearListY := List.mem_filter.mpr ⟨List.mem_finRange y, hy⟩
      have h1 := List.all_eq_true.mp hc x hmx
      have h2 := List.all_eq_true.mp h1 y hmy
      exact beq_iff_eq.mp h2

def checkChain (step : ℕ → ℕ) (a : C) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, m =>
    let p := step m
    checkBoxStep m p a && checkChain step a k p

theorem checkChain_sound (step : ℕ → ℕ) (a : C) (ha : a = 1 ∨ a = -1) :
    ∀ (k : ℕ) (m : ℕ), checkChain step a k m = true →
      ∀ j < k, agreesBox (iterNat step j m) (iterNat step (j + 1) m) a
  | 0, _, _, _, hj => by omega
  | k + 1, m, hc, j, hj => by
    obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp hc
    have iter_shift : ∀ r : ℕ, iterNat step (r + 1) m = iterNat step r (step m) := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        change step (iterNat step (r + 1) m) = step (iterNat step r (step m))
        rw [ih]
    cases j with
    | zero => exact agreesBox_of_check ha h0
    | succ j' =>
      rw [iter_shift j', iter_shift (j' + 1)]
      exact checkChain_sound step a ha k (step m) hrest j' (by omega)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem firstBox : ∀ x y : C, embedBox initBox x y = if (x, y) = (0, 0) then 1 else 0 := by
  decide +kernel

theorem chainMinus8 : checkChain stepBoxMinus (-1) 8 initBox = true := by
  decide +kernel

theorem chainPlus8 : checkChain stepBoxPlus 1 8 (iterNat stepBoxMinus 8 initBox) = true := by
  decide +kernel

def representsBox (L : List C) (p : ℕ) : Prop :=
  ∀ x y : C, paths L (x, y) = embedBox p x y

theorem zeroBox : representsBox [] initBox := by
  intro x y
  rw [firstBox, paths]
  rfl

theorem oneBox {L : List C} {m n : ℕ} (hm : representsBox L m) (a : C) (hc : agreesBox m n a) :
    representsBox (a :: L) n := by
  intro x y
  rw [paths, Fin.sum_univ_four, hc,
    show mark a 0 = (0, a) from rfl, show mark a 1 = (a, 0) from rfl,
    show mark a 2 = (0, 0) from rfl, show mark a 3 = (-a, 0) from rfl]
  simp only [Prod.mk_sub_mk, sub_zero, sub_neg_eq_add, hm _ _]

theorem exact_runBox (step : ℕ → ℕ) (a : C) {m n : ℕ} {L : List C}
    (hm : representsBox L m) (hc : ∀ j < n, agreesBox (iterNat step j m) (iterNat step (j + 1) m) a) :
    representsBox (List.replicate n a ++ L) (iterNat step n m) := by
  induction n with
  | zero => exact hm
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append]
    exact oneBox (ih fun i hi => hc i (by omega)) a (hc j (Nat.lt_succ_self j))

theorem table8 (x y : C) : paths (row 8 1) (x, y) = embedBox boxBal8 x y := by
  have hd := exact_runBox stepBoxMinus (-1) (n := 8) zeroBox
    (checkChain_sound stepBoxMinus (-1) (.inr rfl) 8 initBox chainMinus8)
  rw [List.append_nil] at hd
  exact exact_runBox stepBoxPlus 1 (n := 8) hd
    (checkChain_sound stepBoxPlus 1 (.inl rfl) 8 _ chainPlus8) x y

def list8 : List (ℕ × ℕ × ℕ) :=
  (List.range 33).flatMap fun iu =>
    (List.range 17).filterMap fun iv =>
      let w := getBox boxBal8 (2 + iu) (2 + iv)
      if w == 0 then none
      else some ((112 + iu) % 128, (120 + iv) % 128, w)

def half8 : List (ℕ × ℕ × ℕ) :=
  list8.filterMap fun (u, v, w) =>
    let nu := (128 - u) % 128
    let nv := (128 - v) % 128
    if u == nu && v == nv then some (u, v, w)
    else if u < nu || (u == nu && v < nv) then some (u, v, 2 * w)
    else none

def half8Pos : List (Pos × ℕ) :=
  half8.map fun (u, v, wt) => ((⟨u % 128, by omega⟩, ⟨v % 128, by omega⟩), wt)

def samePos (p w : Pos) : Bool := (p.1.val == w.1.val) && (p.2.val == w.2.val)

theorem samePos_iff (p w : Pos) : samePos p w = true ↔ p = w := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [samePos]⟩
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact Prod.ext (Fin.ext (beq_iff_eq.mp h1)) (Fin.ext (beq_iff_eq.mp h2))

def weightAt : List (Pos × ℕ) → Pos → ℕ
  | [], _ => 0
  | (p, wt) :: rest, w => (if samePos p w then wt else 0) + weightAt rest w

theorem foldl_add_eq_sum {α : Type} (L : List α) (g : α → ℕ) (acc : ℕ) :
    L.foldl (fun s x => s + g x) acc = acc + (L.map g).sum := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

theorem list_sum_eq_univ_sum (L : List (Pos × ℕ)) (f : Pos → ℕ) :
    (L.map fun p => p.2 * f p.1).sum = ∑ w : Pos, weightAt L w * f w := by
  induction L with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    symm
    exact Finset.sum_eq_zero fun w _ => zero_mul (f w)
  | cons hd tl ih =>
    rcases hd with ⟨p, wt⟩
    rw [List.map_cons, List.sum_cons, ih]
    have hsplit : (∑ w : Pos, weightAt ((p, wt) :: tl) w * f w) =
        (∑ w : Pos, (if samePos p w then wt else 0) * f w) +
          ∑ w : Pos, weightAt tl w * f w := by
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => add_mul _ _ (f w)
    have hsingle : (∑ w : Pos, (if samePos p w then wt else 0) * f w) = wt * f p := by
      rw [Finset.sum_eq_single p]
      · have hst : samePos p p = true := (samePos_iff p p).mpr rfl
        simp [hst]
      · intro w _ hw
        have hsf : samePos p w = false :=
          Bool.eq_false_iff.mpr fun h => hw ((samePos_iff p w).mp h).symm
        simp [hsf]
      · intro hp
        exact False.elim (hp (Finset.mem_univ p))
    rw [hsplit, hsingle]

theorem weightAt_eq_zero_of_forall {L : List (Pos × ℕ)} {w : Pos}
    (h : ∀ p ∈ L, p.1 ≠ w) : weightAt L w = 0 := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, wt⟩
    have hne : p ≠ w := h (p, wt) List.mem_cons_self
    have hsf : samePos p w = false :=
      Bool.eq_false_iff.mpr fun hs => hne ((samePos_iff p w).mp hs)
    rw [weightAt, hsf]
    simpa using ih fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem half8_inBox : ∀ p ∈ half8Pos, inBox p.1 = true := by decide +kernel

theorem inBox_neg (w : Pos) : inBox (-w) = inBox w :=
  (by decide +kernel : ∀ x y : C, inBox (-(x, y)) = inBox (x, y)) w.1 w.2

theorem embedBox_outside (w : Pos) (h : inBox w = false) :
    embedBox boxBal8 w.1 w.2 = 0 := by
  rcases w with ⟨x, y⟩
  unfold inBox at h
  unfold embedBox
  by_cases hx1 : x.val ≤ 16
  · by_cases hy1 : y.val ≤ 8
    · simp [hx1, hy1] at h
    · by_cases hy2 : 120 ≤ y.val
      · simp [hx1, hy2] at h
      · simp [hx1, hy1, hy2]
  · by_cases hx2 : 112 ≤ x.val
    · by_cases hy1 : y.val ≤ 8
      · simp [hx2, hy1] at h
      · by_cases hy2 : 120 ≤ y.val
        · simp [hx2, hy2] at h
        · simp [hx1, hx2, hy1, hy2]
    · simp [hx1, hx2]

def boxPos (iu : Fin 33) (iv : Fin 17) : Pos :=
  (⟨(112 + iu.val) % 128, by omega⟩, ⟨(120 + iv.val) % 128, by omega⟩)

theorem coverX : ∀ x : C, (decide (x.val ≤ 16) || decide (112 ≤ x.val)) = true →
    ∃ iu : Fin 33, (⟨(112 + iu.val) % 128, by omega⟩ : C) = x := by
  decide +kernel

theorem coverY : ∀ y : C, (decide (y.val ≤ 8) || decide (120 ≤ y.val)) = true →
    ∃ iv : Fin 17, (⟨(120 + iv.val) % 128, by omega⟩ : C) = y := by
  decide +kernel

theorem inBox_cover (w : Pos) (h : inBox w = true) :
    ∃ (iu : Fin 33) (iv : Fin 17), boxPos iu iv = w := by
  rcases w with ⟨x, y⟩
  obtain ⟨iu, rfl⟩ := coverX x (Bool.and_eq_true_iff.mp h).1
  obtain ⟨iv, rfl⟩ := coverY y (Bool.and_eq_true_iff.mp h).2
  exact ⟨iu, iv, rfl⟩

theorem half8_box_symm : ∀ (iu : Fin 33) (iv : Fin 17),
    let w := boxPos iu iv
    weightAt half8Pos w + weightAt half8Pos (-w) = 2 * embedBox boxBal8 w.1 w.2 := by
  decide +kernel

theorem half8_symm_all (w : Pos) :
    weightAt half8Pos w + weightAt half8Pos (-w) = 2 * embedBox boxBal8 w.1 w.2 := by
  cases hb : inBox w
  · have hw0 : weightAt half8Pos w = 0 :=
      weightAt_eq_zero_of_forall fun p hp he => by
        have hi := half8_inBox p hp
        rw [he, hb] at hi
        cases hi
    have hnw0 : weightAt half8Pos (-w) = 0 :=
      weightAt_eq_zero_of_forall fun p hp he => by
        have hi := half8_inBox p hp
        rw [he, inBox_neg, hb] at hi
        cases hi
    rw [hw0, hnw0, embedBox_outside w hb]
  · obtain ⟨iu, iv, rfl⟩ := inBox_cover w hb
    exact half8_box_symm iu iv

theorem half8_sum_eq (f : Pos → ℕ) (hf : ∀ w : Pos, f (-w) = f w) :
    half8.foldl (fun acc (u, v, wt) =>
      acc + wt * f (⟨u % 128, by omega⟩, ⟨v % 128, by omega⟩)) 0 =
      ∑ w : Pos, paths (row 8 1) w * f w := by
  rw [foldl_add_eq_sum, zero_add]
  have hmap : (half8.map fun (u, v, wt) => wt * f (⟨u % 128, by omega⟩, ⟨v % 128, by omega⟩)) =
      (half8Pos.map fun p => p.2 * f p.1) := by
    simp [half8Pos, List.map_map]
  rw [hmap, list_sum_eq_univ_sum]
  suffices h2 : 2 * (∑ w : Pos, weightAt half8Pos w * f w) =
      2 * (∑ w : Pos, paths (row 8 1) w * f w) from Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
  have hneg : (∑ w : Pos, weightAt half8Pos w * f w) =
      ∑ w : Pos, weightAt half8Pos (-w) * f w := by
    refine Fintype.sum_equiv (Equiv.neg Pos) _ _ fun w => ?_
    simp [hf w]
  rw [two_mul, Finset.mul_sum]
  nth_rw 2 [hneg]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [←add_mul, half8_symm_all w, table8 w.1 w.2, mul_assoc]
end Circuit.LevelSeven
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

module
public import FormalProof4FHE.TFHE.PBSPostLowWalk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.PostLow
open Double Triple.Dormant Transcript Harmonic
open scoped Classical

abbrev Base72 : ℕ := 2 ^ 72

def packRowAux : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => f 0 + Base72 * packRowAux k (fun y => f (y + 1))

theorem packRowAux_lt (k : ℕ) (f : ℕ → ℕ) (hf : ∀ y < k, f y < Base72) :
    packRowAux k f < Base72 ^ k := by
  induction k generalizing f with
  | zero => simp [packRowAux]
  | succ k ih =>
    rw [packRowAux, pow_succ']
    have h0 := hf 0 (Nat.zero_lt_succ k)
    have hrest := ih (fun y => f (y + 1)) (fun y hy => hf (y + 1) (Nat.succ_lt_succ hy))
    have hmul : Base72 * (packRowAux k (fun y => f (y + 1)) + 1) ≤ Base72 * Base72 ^ k :=
      Nat.mul_le_mul_left Base72 hrest
    rw [mul_add, mul_one] at hmul
    omega

theorem packRowAux_add (k : ℕ) (f g : ℕ → ℕ) :
    packRowAux k (fun y => f y + g y) = packRowAux k f + packRowAux k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [packRowAux, ih, mul_add]
    omega

theorem packRowAux_congr (k : ℕ) (f g : ℕ → ℕ) (h : ∀ y < k, f y = g y) :
    packRowAux k f = packRowAux k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [packRowAux, packRowAux, h 0 (Nat.zero_lt_succ k),
      ih (fun y => f (y + 1)) (fun y => g (y + 1)) (fun y hy => h (y + 1) (Nat.succ_lt_succ hy))]

theorem packRowAux_split (a b : ℕ) (f : ℕ → ℕ) :
    packRowAux (a + b) f = packRowAux a f + Base72 ^ a * packRowAux b (fun y => f (a + y)) := by
  induction a generalizing f with
  | zero => simp [packRowAux]
  | succ a ih =>
    rw [Nat.succ_add, packRowAux, packRowAux, ih (fun y => f (y + 1)), mul_add, pow_succ']
    have hfun : (fun y => f (a + y + 1)) = (fun y => f (a + 1 + y)) := by
      funext y; congr 1; omega
    rw [hfun]
    ring

theorem packRowAux_get (k y : ℕ) (f : ℕ → ℕ) (hf : ∀ i < k, f i < Base72) (hy : y < k) :
    (packRowAux k f / Base72 ^ y) % Base72 = f y := by
  have hsp : k = y + (k - y) := by omega
  rw [hsp, packRowAux_split y (k - y) f]
  have hlt : packRowAux y f < Base72 ^ y :=
    packRowAux_lt y f (fun i hi => hf i (by omega))
  have hpos : 0 < Base72 ^ y := by positivity
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
  obtain ⟨r, hr⟩ : ∃ r, k - y = r + 1 := ⟨k - y - 1, by omega⟩
  rw [hr, packRowAux, add_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf y hy)]

def rotRow (m s r : ℕ) : ℕ :=
  r / Base72 ^ (m - s) + Base72 ^ s * (r % Base72 ^ (m - s))

theorem rotRow_pack (m s : ℕ) (hs : s < m) (f : ℕ → ℕ) (hf : ∀ y < m, f y < Base72) :
    rotRow m s (packRowAux m f) =
      packRowAux m (fun y => f ((y + m - s) % m)) := by
  have hsp1 : m = (m - s) + s := by omega
  have hsp2 : m = s + (m - s) := by omega
  have hlt : packRowAux (m - s) f < Base72 ^ (m - s) :=
    packRowAux_lt (m - s) f (fun y hy => hf y (by omega))
  have hpos : 0 < Base72 ^ (m - s) := by positivity
  have hpack : packRowAux m f =
      packRowAux (m - s) f + Base72 ^ (m - s) * packRowAux s (fun y => f (m - s + y)) := by
    conv_lhs => rw [hsp1]
    exact packRowAux_split (m - s) s f
  have hdiv : packRowAux m f / Base72 ^ (m - s) = packRowAux s (fun y => f (m - s + y)) := by
    rw [hpack, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
  have hmod : packRowAux m f % Base72 ^ (m - s) = packRowAux (m - s) f := by
    rw [hpack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [rotRow, hdiv, hmod]
  have hsplit := packRowAux_split s (m - s) (fun y => f ((y + m - s) % m))
  rw [← hsp2] at hsplit
  rw [hsplit]
  congr 1
  · refine packRowAux_congr s _ _ fun y hy => ?_
    congr 1
    have h1 : y + m - s = m - s + y := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  · congr 1
    refine packRowAux_congr (m - s) _ _ fun y hy => ?_
    congr 1
    have h2 : s + y + m - s = y + m := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

def initBoard (m : ℕ) : List ℕ :=
  1 :: List.replicate (m - 1) 0

def stepBoard (m a : ℕ) (rows : List ℕ) : List ℕ :=
  List.ofFn fun x : Fin m =>
    rotRow m a (rows.getD x.val 0) +
      rows.getD ((x.val + m - a) % m) 0 +
      rows.getD x.val 0 +
      rows.getD ((x.val + a) % m) 0

def runBoard (m : ℕ) : List ℕ → List ℕ
  | [] => initBoard m
  | a :: L => stepBoard m a (runBoard m L)

def unpackCell (rows : List ℕ) (x y : ℕ) : ℕ :=
  (rows.getD x 0 / Base72 ^ y) % Base72

def checkAllBoard (m M : ℕ) (rows : List ℕ) : Bool :=
  (List.finRange m).all fun x =>
    (List.finRange m).all fun y =>
      decide (unpackCell rows x.val y.val ≤ M)

def rowFun {d : ℕ} (L : List (C d)) (x : C d) (y : ℕ) : ℕ :=
  if h : y < 2 ^ d then paths L (x, ⟨y, h⟩) else 0

theorem packRowAux_zero (k : ℕ) : packRowAux k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [packRowAux, ih]

theorem runBoard_eq {d : ℕ} (L : List (C d)) (hL : L.length ≤ 35) :
    (runBoard (2 ^ d) (L.map Fin.val)).length = 2 ^ d ∧
      ∀ x : C d, (runBoard (2 ^ d) (L.map Fin.val)).getD x.val 0 =
        packRowAux (2 ^ d) (rowFun L x) := by
  have hm_pos : 0 < 2 ^ d := by positivity
  induction L with
  | nil =>
    refine ⟨by simp [runBoard, initBoard]; omega, fun x => ?_⟩
    simp only [List.map_nil, runBoard, initBoard]
    by_cases hx : x.val = 0
    · have hx0 : x = 0 := Fin.ext hx
      subst hx0
      have hhd : (1 :: List.replicate (2 ^ d - 1) 0).getD (0 : C d).val 0 = 1 := rfl
      rw [hhd]
      obtain ⟨r, hr⟩ : ∃ r, 2 ^ d = r + 1 := ⟨2 ^ d - 1, by omega⟩
      have hpr : packRowAux (2 ^ d) (rowFun ([] : List (C d)) 0) =
          rowFun ([] : List (C d)) 0 0 +
            Base72 * packRowAux r (fun y => rowFun ([] : List (C d)) 0 (y + 1)) := by
        conv_lhs => arg 1; rw [hr]
        rfl
      rw [hpr]
      have h0 : rowFun ([] : List (C d)) 0 0 = 1 := by simp [rowFun, paths]
      have hrest : packRowAux r (fun y => rowFun ([] : List (C d)) 0 (y + 1)) = 0 := by
        rw [← packRowAux_zero r]
        refine packRowAux_congr r _ _ fun y hy => ?_
        have hlt : y + 1 < 2 ^ d := by omega
        simp only [rowFun, hlt, ↓reduceDIte, paths]
        refine ite_eq_right fun heq => ?_
        have hval := congrArg (fun p : Pos d => p.2.val) heq
        simp at hval
      rw [h0, hrest, mul_zero, add_zero]
    · have hgt : 0 < x.val := by omega
      have hget : (1 :: List.replicate (2 ^ d - 1) 0).getD x.val 0 = 0 := by
        obtain ⟨k, hk⟩ : ∃ k, x.val = k + 1 := ⟨x.val - 1, by omega⟩
        rw [hk]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_replicate]
        split <;> rfl
      rw [hget, ← packRowAux_zero (2 ^ d)]
      refine packRowAux_congr (2 ^ d) _ _ fun y hy => ?_
      simp only [rowFun, hy, ↓reduceDIte, paths]
      symm
      refine ite_eq_right fun heq => ?_
      have hval := congrArg (fun p : Pos d => p.1.val) heq
      exact hx hval
  | cons a L ih =>
    have hL' : L.length ≤ 35 := by simp at hL; omega
    obtain ⟨hlen, hrow⟩ := ih hL'
    have hsmall : ∀ (u : C d) (y : ℕ), y < 2 ^ d → rowFun L u y < Base72 := by
      intro u y hy
      simp only [rowFun, hy, ↓reduceDIte]
      have h4 : paths L (u, ⟨y, hy⟩) ≤ 4 ^ 35 :=
        (paths_le_four_pow L _).trans (Nat.pow_le_pow_right (by decide) hL')
      exact lt_of_le_of_lt h4 (by decide : 4 ^ 35 < Base72)
    refine ⟨by simp [List.map_cons, runBoard, stepBoard], fun x => ?_⟩
    simp only [List.map_cons, runBoard, stepBoard]
    have hgetFn : (List.ofFn fun u : C d =>
        rotRow (2 ^ d) a.val ((runBoard (2 ^ d) (L.map Fin.val)).getD u.val 0) +
          (runBoard (2 ^ d) (L.map Fin.val)).getD ((u.val + 2 ^ d - a.val) % 2 ^ d) 0 +
          (runBoard (2 ^ d) (L.map Fin.val)).getD u.val 0 +
          (runBoard (2 ^ d) (L.map Fin.val)).getD ((u.val + a.val) % 2 ^ d) 0).getD x.val 0 =
        rotRow (2 ^ d) a.val ((runBoard (2 ^ d) (L.map Fin.val)).getD x.val 0) +
          (runBoard (2 ^ d) (L.map Fin.val)).getD ((x.val + 2 ^ d - a.val) % 2 ^ d) 0 +
          (runBoard (2 ^ d) (L.map Fin.val)).getD x.val 0 +
          (runBoard (2 ^ d) (L.map Fin.val)).getD ((x.val + a.val) % 2 ^ d) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [x.isLt]
    rw [hgetFn]
    have hsub_val : (x - a).val = (x.val + 2 ^ d - a.val) % 2 ^ d := by
      rw [Fin.val_sub]
      congr 1; omega
    have hadd_val : (x + a).val = (x.val + a.val) % 2 ^ d := Fin.val_add x a
    rw [hrow x, ← hsub_val, hrow (x - a), ← hadd_val, hrow (x + a),
      rotRow_pack (2 ^ d) a.val a.isLt (rowFun L x) (hsmall x),
      ← packRowAux_add, ← packRowAux_add, ← packRowAux_add]
    refine packRowAux_congr (2 ^ d) _ _ fun y hy => ?_
    let yf : C d := ⟨y, hy⟩
    have hy_sub : (yf - a).val = (y + 2 ^ d - a.val) % 2 ^ d := by
      rw [Fin.val_sub]; dsimp [yf]; congr 1; omega
    have h1 : rowFun L x ((y + 2 ^ d - a.val) % 2 ^ d) = paths L (x, yf - a) := by
      rw [← hy_sub]
      simp [rowFun, (yf - a).isLt]
    have h2 : rowFun L (x - a) y = paths L (x - a, yf) := by simp [rowFun, hy, yf]
    have h3 : rowFun L x y = paths L (x, yf) := by simp [rowFun, hy, yf]
    have h4 : rowFun L (x + a) y = paths L (x + a, yf) := by simp [rowFun, hy, yf]
    have h5 : rowFun (a :: L) x y = paths (a :: L) (x, yf) := by simp [rowFun, hy, yf]
    have hm0 : mark a 0 = (0, a) := rfl
    have hm1 : mark a 1 = (a, 0) := rfl
    have hm2 : mark a 2 = (0, 0) := rfl
    have hm3 : mark a 3 = (-a, 0) := rfl
    rw [h1, h2, h3, h4, h5, paths, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    simp only [Prod.mk_sub_mk, sub_zero, sub_neg_eq_add]

theorem unpackCell_eq {d : ℕ} (L : List (C d)) (hL : L.length ≤ 35) (z : Pos d) :
    unpackCell (runBoard (2 ^ d) (L.map Fin.val)) z.1.val z.2.val = paths L z := by
  have hrow := (runBoard_eq L hL).2 z.1
  rw [unpackCell, hrow, packRowAux_get (2 ^ d) z.2.val (rowFun L z.1)]
  · simp [rowFun, z.2.isLt]
  · intro y hy
    simp only [rowFun, hy, ↓reduceDIte]
    have h4 : paths L (z.1, ⟨y, hy⟩) ≤ 4 ^ 35 :=
      (paths_le_four_pow L _).trans (Nat.pow_le_pow_right (by decide) hL)
    exact lt_of_le_of_lt h4 (by decide : 4 ^ 35 < Base72)
  · exact z.2.isLt

theorem checkAllBoard_sound {d M : ℕ} (L : List (C d)) (hL : L.length ≤ 35)
    (h : checkAllBoard (2 ^ d) M (runBoard (2 ^ d) (L.map Fin.val)) = true) :
    ∀ z : Pos d, paths L z ≤ M := by
  intro z
  rw [← unpackCell_eq L hL z]
  unfold checkAllBoard at h
  rw [List.all_eq_true] at h
  have hx := h z.1 (List.mem_finRange z.1)
  rw [List.all_eq_true] at hx
  exact of_decide_eq_true (hx z.2 (List.mem_finRange z.2))

theorem map_val_replicate {d : ℕ} (k : ℕ) (a : C d) :
    (List.replicate k a).map Fin.val = List.replicate k a.val :=
  List.map_replicate

theorem map_val_row {d : ℕ} (k : ℕ) (a : C d) :
    (row k a).map Fin.val = List.replicate k a.val ++ List.replicate k (-a).val := by
  simp [row]

-- Exact kernel path bounds for grids d = 2, 3, 4, 5!
theorem d2_check :
    checkAllBoard 4 1143648 (runBoard 4 (List.replicate 12 1)) = true := by
  decide +kernel

theorem bound_d2 (z : Pos 2) :
    paths (List.replicate 12 (1 : C 2)) z ≤ 1143648 :=
  checkAllBoard_sound _ (by decide) (by simpa [map_val_replicate] using d2_check) z

theorem d3_check :
    checkAllBoard 8 1713256096960 (runBoard 8 (List.replicate 23 1)) = true := by
  decide +kernel

theorem bound_d3 (z : Pos 3) :
    paths (List.replicate 23 (1 : C 3)) z ≤ 1713256096960 :=
  checkAllBoard_sound _ (by decide) (by simpa [map_val_replicate] using d3_check) z

theorem d4_unit_check :
    checkAllBoard 16 4394177710551003144 (runBoard 16 (List.replicate 34 1)) = true := by
  decide +kernel

theorem bound_d4_unit (z : Pos 4) :
    paths (List.replicate 34 (1 : C 4)) z ≤ 4394177710551003144 :=
  checkAllBoard_sound _ (by decide) (by simpa [map_val_replicate] using d4_unit_check) z

def isBad4 (b : C 4) : Bool :=
  b.val == 0 || b.val == 1 || b.val == 15 || b.val == 8

theorem d4_pair_check :
    ∀ b : C 4, isBad4 b = false →
      unpackCell (runBoard 16 (List.replicate 4 1 ++ List.replicate 4 15 ++
        List.replicate 8 b.val ++ List.replicate 8 (-b).val)) 0 0 ≤ 2134059785792 := by
  decide +kernel

theorem bound_d4_pair (b : C 4) (hb : isBad4 b = false) :
    paths (row 4 (1 : C 4) ++ row 8 b) 0 ≤ 2134059785792 := by
  have hlen : (row 4 (1 : C 4) ++ row 8 b).length ≤ 35 := by simp [row]
  rw [← unpackCell_eq _ hlen 0]
  have hmap : (row 4 (1 : C 4) ++ row 8 b).map Fin.val =
      List.replicate 4 1 ++ List.replicate 4 15 ++
        List.replicate 8 b.val ++ List.replicate 8 (-b).val := by
    simp [row]
  rw [hmap]
  exact d4_pair_check b hb

theorem d5_unit_check :
    unpackCell (runBoard 32 (List.replicate 16 1 ++ List.replicate 16 31)) 0 0 ≤
      296219343194357762 := by
  decide +kernel

theorem bound_d5_unit :
    paths (row 16 (1 : C 5)) 0 ≤ 296219343194357762 := by
  have hlen : (row 16 (1 : C 5)).length ≤ 35 := by simp [row]
  rw [← unpackCell_eq _ hlen 0]
  have hmap : (row 16 (1 : C 5)).map Fin.val =
      List.replicate 16 1 ++ List.replicate 16 31 := by
    simp [row]
  rw [hmap]
  exact d5_unit_check

def isTwo5 (b : C 5) : Bool := b.val == 2 || b.val == 30

def isBad5Core (b : C 5) : Bool :=
  b.val == 0 || b.val == 1 || b.val == 31 || b.val == 16

def isBad5 (b : C 5) : Bool := isBad5Core b || isTwo5 b

theorem d5_two_check :
    ∀ b : C 5, isTwo5 b = true →
      unpackCell (runBoard 32 (List.replicate 6 1 ++ List.replicate 6 31 ++
        List.replicate 8 b.val ++ List.replicate 8 (-b).val)) 0 0 ≤ 484889495407752 := by
  decide +kernel

theorem bound_d5_two (b : C 5) (hb : isTwo5 b = true) :
    paths (row 6 (1 : C 5) ++ row 8 b) 0 ≤ 484889495407752 := by
  have hlen : (row 6 (1 : C 5) ++ row 8 b).length ≤ 35 := by simp [row]
  rw [← unpackCell_eq _ hlen 0]
  have hmap : (row 6 (1 : C 5) ++ row 8 b).map Fin.val =
      List.replicate 6 1 ++ List.replicate 6 31 ++
        List.replicate 8 b.val ++ List.replicate 8 (-b).val := by
    simp [row]
  rw [hmap]
  exact d5_two_check b hb

theorem d5_pair_check :
    ∀ b : C 5, isBad5 b = false →
      unpackCell (runBoard 32 (List.replicate 6 1 ++ List.replicate 6 31 ++
        List.replicate 8 b.val ++ List.replicate 8 (-b).val)) 0 0 ≤ 331272201321600 := by
  decide +kernel

theorem bound_d5_pair (b : C 5) (hb : isBad5 b = false) :
    paths (row 6 (1 : C 5) ++ row 8 b) 0 ≤ 331272201321600 := by
  have hlen : (row 6 (1 : C 5) ++ row 8 b).length ≤ 35 := by simp [row]
  rw [← unpackCell_eq _ hlen 0]
  have hmap : (row 6 (1 : C 5) ++ row 8 b).map Fin.val =
      List.replicate 6 1 ++ List.replicate 6 31 ++
        List.replicate 8 b.val ++ List.replicate 8 (-b).val := by
    simp [row]
  rw [hmap]
  exact d5_pair_check b hb

end Circuit.PostLow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

module
public import FormalProof4FHE.TFHE.PBSPostRank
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
open Letters (Alphabet WordPair letter)
open ShuffleSum (fibres disp preimage)

abbrev C (d : ℕ) := Fin (2 ^ d)
abbrev Pos (d : ℕ) := C d × C d

instance (d : ℕ) : NeZero (2 ^ d) := ⟨Nat.pos_iff_ne_zero.mp (by positivity)⟩

def mark {d : ℕ} (a : C d) (i : Alphabet) : Pos d :=
  match i.val with
  | 0 => (0, a)
  | 1 => (a, 0)
  | 2 => (0, 0)
  | _ => (-a, 0)

theorem flip {d : ℕ} (a : C d) (i : Alphabet) : mark (-a) i = -mark a i := by
  fin_cases i <;> simp [mark]

def paths {d : ℕ} : List (C d) → Pos d → ℕ
  | [], z => if z = 0 then 1 else 0
  | a :: L, z => ∑ i, paths L (z - mark a i)

theorem counts {d n : ℕ} (V : Fin n → C d) (z : Pos d) :
    (preimage (mark ∘ V) z).card = paths (List.ofFn V) z := by
  induction n generalizing z with
  | zero =>
    by_cases h : z = 0
    · simp [h, preimage, disp, paths]
    simp [h, Ne.symm h, preimage, disp, paths]
  | succ n ih =>
    have he : mark ∘ V = Fin.cons (mark (V 0)) (fun i : Fin n => mark (V i.succ)) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he, ShuffleSum.counts, List.ofFn_succ, paths]
    exact Finset.sum_congr rfl fun i _ => ih (fun j => V j.succ) _

theorem bound {d n M : ℕ} (V : Fin n → C d) (h : ∀ z, paths (List.ofFn V) z ≤ M) :
    fibres (mark ∘ V) M :=
  fun z => (counts V z).trans_le (h z)

theorem paths_sum {d : ℕ} (L : List (C d)) : (∑ z : Pos d, paths L z) = 4 ^ L.length := by
  induction L with
  | nil =>
    simp only [paths, List.length_nil, pow_zero]
    rw [Finset.sum_eq_single (0 : Pos d)]
    · simp
    · intro z _ hz; exact ite_eq_right hz
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | cons a L ih =>
    simp only [paths, List.length_cons, pow_succ']
    rw [Finset.sum_comm]
    have hshift (i : Alphabet) : (∑ z : Pos d, paths L (z - mark a i)) = 4 ^ L.length := by
      rw [← ih]
      exact Fintype.sum_equiv (Equiv.subRight (mark a i)) _ _ (fun _ => rfl)
    simp only [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rfl

theorem paths_le_four_pow {d : ℕ} (L : List (C d)) (z : Pos d) :
    paths L z ≤ 4 ^ L.length := by
  rw [← paths_sum L]
  exact Finset.single_le_sum (f := paths L) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)

theorem swap {d : ℕ} (a b : C d) (L : List (C d)) (z : Pos d) :
    paths (a :: b :: L) z = paths (b :: a :: L) z := by
  simp only [paths]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [sub_sub, add_comm (mark a j), ← sub_sub]

theorem perm {d : ℕ} {L R : List (C d)} (z : Pos d) (h : L.Perm R) :
    paths L z = paths R z := by
  induction h generalizing z with
  | nil => rfl
  | cons a _ ih =>
    simp only [paths]
    exact Finset.sum_congr rfl fun i _ => ih _
  | swap a b L => exact swap b a L z
  | trans _ _ ih₁ ih₂ => exact (ih₁ z).trans (ih₂ z)

def opposite {d : ℕ} (L : List (C d)) := L.map fun a => -a

theorem reverse_sign {d : ℕ} (L : List (C d)) (z : Pos d) :
    paths (opposite L) z = paths L (-z) := by
  induction L generalizing z with
  | nil =>
    simp only [opposite, List.map_nil, paths]
    by_cases h : z = 0
    · simp [h]
    have hn : -z ≠ 0 := neg_ne_zero.mpr h
    simp [h, hn]
  | cons a L ih =>
    change paths (-a :: opposite L) z = paths (a :: L) (-z)
    rw [paths, paths]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih, flip, neg_sub]
    congr 1
    abel

theorem split {d : ℕ} (L R : List (C d)) (z : Pos d) :
    paths (L ++ R) z = ∑ w : Pos d, paths L w * paths R (z - w) := by
  induction L generalizing z with
  | nil =>
    rw [List.nil_append]
    symm
    rw [Finset.sum_eq_single (0 : Pos d)]
    · simp [paths]
    · intro w _ hw; simp [paths, hw]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | cons a L ih =>
    simp only [List.cons_append, paths, ih, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun w i => paths L (w - mark a i) * paths R (z - w))]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Fintype.sum_equiv (Equiv.addRight (mark a i)) _ _ fun w => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [← sub_sub, sub_right_comm]

def collision {d : ℕ} (L : List (C d)) := paths (L ++ opposite L) 0

theorem squares {d : ℕ} (L : List (C d)) :
    collision L = ∑ w : Pos d, paths L w ^ 2 := by
  rw [collision, split]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [reverse_sign, zero_sub, neg_neg, sq]

theorem join {d M : ℕ} (L R : List (C d)) (z : Pos d)
    (hL : collision L ≤ M) (hR : collision R ≤ M) :
    paths (L ++ R) z ≤ M := by
  rw [split]
  have hsq : (∑ w : Pos d, paths L w * paths R (z - w)) ^ 2 ≤
      (∑ w : Pos d, paths L w ^ 2) * (∑ w : Pos d, paths R (z - w) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hr : (∑ w : Pos d, paths R (z - w) ^ 2) = collision R := by
    rw [squares]
    exact Fintype.sum_equiv (Equiv.subLeft z) _ _ (fun _ => rfl)
  rw [← squares, hr] at hsq
  have hle : (∑ w : Pos d, paths L w * paths R (z - w)) ^ 2 ≤ M ^ 2 :=
    hsq.trans (by rw [sq]; exact Nat.mul_le_mul hL hR)
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le M) hle

theorem cross {d : ℕ} (A B U V : List (C d)) :
    (A ++ B ++ (U ++ V)).Perm (A ++ U ++ (B ++ V)) := by
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc B U V).append_left A

def stretch {d : ℕ} : ℕ → List (C d) → List (C d)
  | 0, u => u
  | k + 1, u => stretch k u ++ opposite (stretch k u)

theorem distribute {d : ℕ} (L R : List (C d)) (k : ℕ) :
    (stretch k (L ++ R)).Perm (stretch k L ++ stretch k R) := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    simp only [stretch]
    apply List.Perm.trans (ih.append (ih.map (fun a => -a)))
    rw [List.map_append]
    exact cross _ _ _ _

theorem repeated {d : ℕ} (k : ℕ) (a : C d) :
    (stretch (k + 1) [a]).Perm (List.replicate (2 ^ k) a ++ List.replicate (2 ^ k) (-a)) := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rw [stretch]
    apply List.Perm.trans (ih.append (ih.map (fun b => -b)))
    simp only [List.map_append, List.map_replicate, neg_neg, pow_succ,
      Nat.mul_two, List.replicate_add]
    exact ((List.perm_append_comm.append_left _).trans (cross _ _ _ _))

def row {d : ℕ} (k : ℕ) (a : C d) := List.replicate k a ++ List.replicate k (-a)

def cost {d : ℕ} (G : List (C d)) (k : ℕ) (L : List (C d)) :=
  paths (G ++ opposite G ++ stretch k L) 0

theorem layer {d : ℕ} (G L : List (C d)) (k : ℕ) :
    collision (G ++ stretch k L) = cost G (k + 1) L := by
  rw [collision, cost, stretch]
  apply perm
  simp only [opposite, List.map_append]
  exact cross _ _ _ _

theorem symmetric {d : ℕ} (G L : List (C d)) (k : ℕ) :
    cost (opposite G) k L = cost G k L := by
  have hh : opposite (opposite G) = G := by simp [opposite]
  rw [cost, cost, hh]
  exact perm 0 (List.perm_append_comm.append_right _)

theorem halves {d M : ℕ} (G L R : List (C d)) (k : ℕ)
    (hL : cost G (k + 1) L ≤ M) (hR : cost G (k + 1) R ≤ M) :
    cost G k (L ++ R) ≤ M := by
  have hu := (distribute L R k).append_left (G ++ opposite G)
  have he := hu.trans (cross _ _ _ _)
  rw [cost, perm 0 he]
  apply join
  · rwa [layer]
  rwa [layer, symmetric]

theorem reduce_singles {d M : ℕ} (G : List (C d)) (k m : ℕ) (L : List (C d))
    (hl : L.length = 2 ^ m) (h : ∀ b ∈ L, cost G (k + m) [b] ≤ M) :
    cost G k L ≤ M := by
  induction m generalizing k L with
  | zero =>
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hl
    exact h b (List.mem_singleton_self b)
  | succ m ih =>
    rw [pow_succ] at hl
    rw [← List.take_append_drop (2 ^ m) L]
    apply halves
    · refine ih (k + 1) _ (by rw [List.length_take]; omega) fun b hb => ?_
      rw [show k + 1 + m = k + (m + 1) by omega]
      exact h b (List.mem_of_mem_take hb)
    · refine ih (k + 1) _ (by rw [List.length_drop]; omega) fun b hb => ?_
      rw [show k + 1 + m = k + (m + 1) by omega]
      exact h b (List.mem_of_mem_drop hb)

theorem unit_single_step {d M : ℕ} (g1 : ℕ) (z : Pos d) (L : List (C d))
    (hl : L.length = 16)
    (h : ∀ b ∈ L, paths (row g1 (1 : C d) ++ row 8 b) 0 ≤ M) :
    paths (List.replicate (2 * g1) (1 : C d) ++ L) z ≤ M := by
  let G := List.replicate g1 (1 : C d)
  have hh (b : C d) (hb : b ∈ L) : cost G 4 [b] ≤ M := by
    have hd : (stretch 4 [b]).Perm (row 8 b) := repeated 3 b
    rw [cost, perm 0 (hd.append_left (G ++ opposite G))]
    simpa only [G, opposite, List.map_replicate, row] using h b hb
  have he (U : List (C d)) (hu : U.length = 8) (hm : ∀ b ∈ U, b ∈ L) :
      collision (G ++ U) ≤ M := by
    rw [show U = stretch 0 U from rfl, layer]
    exact reduce_singles G 1 3 U hu fun b hb => hh b (hm b hb)
  rw [show 2 * g1 = g1 + g1 by omega, List.replicate_add,
    ← List.take_append_drop 8 L, perm z (cross _ _ _ _)]
  exact join _ _ _
    (he _ (by rw [List.length_take]; omega) fun _ hb => List.mem_of_mem_take hb)
    (he _ (by rw [List.length_drop]; omega) fun _ hb => List.mem_of_mem_drop hb)

theorem replicate_collision {d M : ℕ} (k : ℕ) (z : Pos d)
    (h : paths (row k (1 : C d)) 0 ≤ M) :
    paths (List.replicate (2 * k) (1 : C d)) z ≤ M := by
  have hc : collision (List.replicate k (1 : C d)) ≤ M := by
    simpa only [collision, opposite, List.map_replicate, row] using h
  rw [show 2 * k = k + k by omega, List.replicate_add]
  exact join _ _ z hc hc

def point (d : ℕ) (hd : d ≤ 16) (a : C d) : Z :=
  ⟨2 ^ (16 - d) * a.val, by
    have hlt := a.isLt
    have hp : 2 ^ (16 - d) * 2 ^ d = 65536 := by
      rw [← pow_add, show 16 - d + d = 16 by omega]; rfl
    calc 2 ^ (16 - d) * a.val < 2 ^ (16 - d) * 2 ^ d :=
          Nat.mul_lt_mul_of_pos_left hlt (by positivity)
      _ = 65536 := hp⟩

theorem point_val (d : ℕ) (hd : d ≤ 16) (a : C d) :
    (point d hd a).val = 2 ^ (16 - d) * a.val := rfl

theorem point_add (d : ℕ) (hd : d ≤ 16) (a b : C d) :
    point d hd (a + b) = point d hd a + point d hd b := by
  apply Fin.ext
  rw [Fin.val_add, point_val, point_val, point_val, Fin.val_add]
  have hp : 2 ^ (16 - d) * 2 ^ d = 65536 := by
    rw [← pow_add, show 16 - d + d = 16 by omega]; rfl
  rw [← Nat.mul_add, ← hp, Nat.mul_mod_mul_left]

theorem point_zero (d : ℕ) (hd : d ≤ 16) : point d hd 0 = 0 := by
  apply Fin.ext
  simp [point]

theorem point_injective (d : ℕ) (hd : d ≤ 16) : Function.Injective (point d hd) := by
  intro a b h
  have hh : 2 ^ (16 - d) * a.val = 2 ^ (16 - d) * b.val := congrArg Fin.val h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (16 - d)) hh)

theorem point_neg (d : ℕ) (hd : d ≤ 16) (a : C d) :
    point d hd (-a) = -point d hd a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← point_add, neg_add_cancel, point_zero]

def odd {d : ℕ} (a : C d) : Prop := a.val % 2 = 1

theorem undo {d : ℕ} (a : C d) (ha : odd a) : ∃ b : C d, a * b = 1 := by
  have hcop : Nat.Coprime a.val (2 ^ d) :=
    ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ha)).symm).pow_right d
  have hbez : (1 : ℤ) = (a.val : ℤ) * Nat.gcdA a.val (2 ^ d) +
      ((2 ^ d : ℕ) : ℤ) * Nat.gcdB a.val (2 ^ d) := by
    have hg := Nat.gcd_eq_gcd_ab a.val (2 ^ d)
    rw [hcop.gcd_eq_one, Nat.cast_one] at hg
    exact hg
  refine ⟨(Nat.gcdA a.val (2 ^ d) : C d), ?_⟩
  have hcast := congrArg (Int.cast : ℤ → C d) hbez.symm
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at hcast
  have h2d : ((2 ^ d : ℕ) : C d) = 0 := Fin.ext (by simp)
  have ha_cast : ((a.val : ℕ) : C d) = a := Fin.cast_val_eq_self a
  rwa [h2d, zero_mul, add_zero, ha_cast] at hcast

def lift (d : ℕ) (hd : d ≤ 16) (a : C d) : Pos d →+ WordPair where
  toFun v := (point d hd (a * v.1), point d hd (a * v.2))
  map_zero' := by simp [point_zero]
  map_add' _ _ := by ext <;> simp [mul_add, point_add]

theorem faithful (d : ℕ) (hd : d ≤ 16) (a : C d) (ha : odd a) :
    Function.Injective (lift d hd a) := by
  obtain ⟨b, hb⟩ := undo a ha
  have hi : Function.Injective (fun i : C d => point d hd (a * i)) := by
    intro x y h
    have he : a * x = a * y := point_injective d hd h
    rw [← one_mul x, ← one_mul y, ← hb, mul_comm a b, mul_assoc, mul_assoc, he]
  intro x y h
  exact Prod.ext (hi (congrArg Prod.fst h)) (hi (congrArg Prod.snd h))

theorem raw_vals :
    Letters.raw 0 = (0, 1) ∧ Letters.raw 1 = (1, 0) ∧
      Letters.raw 2 = (0, 0) ∧ Letters.raw 3 = (-1, 0) := by
  decide +kernel

theorem turn (d : ℕ) (hd : d ≤ 16) (a b : C d) (i : Alphabet) :
    letter (point d hd (a * b)) i = lift d hd a (mark b i) := by
  obtain ⟨h0, h1, h2, h3⟩ := raw_vals
  fin_cases i
  · simp [letter, h0, lift, mark, point_zero]
  · simp [letter, h1, lift, mark, point_zero]
  · simp [letter, h2, lift, mark, point_zero]
  · simp [letter, h3, lift, mark, point_zero, point_neg]

def input {d r : ℕ} (hd : d ≤ 16) (W : Fin r → C d) (a : C d) (i : Fin r) : Z :=
  point d hd (a * W i)

theorem transfer {d r M : ℕ} (hd : d ≤ 16) (W : Fin r → C d) (a : C d) (ha : odd a)
    (hf : fibres (mark ∘ W) M) :
    fibres (letter ∘ input hd W a) M := by
  have he (t : Fin r → Alphabet) :
      disp (letter ∘ input hd W a) t = lift d hd a (disp (mark ∘ W) t) := by
    simp only [disp, Function.comp_apply, input, turn, map_sum]
  exact ShuffleSum.compress _ _ hf fun x y h =>
    faithful d hd a ha (((he x).symm.trans h).trans (he y))

theorem reconstruct {d : ℕ} (hd : d ≤ 16) (x : Z) (hx : 2 ^ (16 - d) ∣ x.val) :
    point d hd (Quarter.index d x) = x := by
  apply Fin.ext
  rw [point_val, Quarter.index]
  exact Nat.mul_div_cancel' hx

theorem relative {d n : ℕ} (hd : d ≤ 16) (q : Tuple n) (a : C d) (ha : odd a)
    (hg : Quarter.grid d q) :
    ∃ v : Fin n → C d, ∀ j, q j = point d hd (a * v j) := by
  obtain ⟨b, hb⟩ := undo a ha
  refine ⟨fun j => b * Quarter.index d (q j), fun j => ?_⟩
  rw [← mul_assoc, hb, one_mul, reconstruct hd (q j) (hg j)]

theorem odd_of_pow_ne_zero {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ 16) (x : C d)
    (h : (2 : Z) ^ (d - 1) * point d hd x ≠ 0) : odd x := by
  by_contra hnot
  apply h
  apply Fin.ext
  rw [Fin.val_mul, PostRank.pow_two_val (by omega : d - 1 < 16), point_val]
  have hev : x.val % 2 = 0 := by unfold odd at hnot; omega
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hev
  have hprod : 2 ^ (d - 1) * (2 ^ (16 - d) * x.val) = 65536 * k := by
    rw [hk]
    have hp : 2 ^ (d - 1) * 2 ^ (16 - d) * 2 = 65536 := by
      rw [← pow_add, ← pow_succ, show d - 1 + (16 - d) + 1 = 16 by omega]; rfl
    calc 2 ^ (d - 1) * (2 ^ (16 - d) * (2 * k))
        = (2 ^ (d - 1) * 2 ^ (16 - d) * 2) * k := by ring
      _ = 65536 * k := by rw [hp]
  change (2 ^ (d - 1) * (2 ^ (16 - d) * x.val)) % 65536 = 0
  rw [hprod]
  exact Nat.mul_mod_right 65536 k

theorem uniform_odd {d n K : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ 16) (q : Tuple n)
    (hg : Quarter.grid d q)
    (hcnt : 2 ^ (d - 1) * K < (Sparse.supp (fun j => (2 : Z) ^ (d - 1) * q j)).card) :
    ∃ a : C d, odd a ∧ K + 1 ≤ (Letters.places q (point d hd a)).card := by
  let S := Sparse.supp (fun j => (2 : Z) ^ (d - 1) * q j)
  let O := (Finset.univ : Finset (C d)).filter fun a => a.val % 2 = 1
  have hcardO : O.card = 2 ^ (d - 1) := by
    let e : Fin (2 ^ (d - 1)) ↪ C d :=
      ⟨fun i => ⟨2 * i.val + 1, by
        have hlt := i.isLt
        have hp : 2 * 2 ^ (d - 1) = 2 ^ d := by
          rw [← pow_succ', show d - 1 + 1 = d by omega]
        omega⟩,
       fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have heq : O = Finset.univ.map e := by
      ext a
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro ha
        have hlt := a.isLt
        have hp : 2 * 2 ^ (d - 1) = 2 ^ d := by
          rw [← pow_succ', show d - 1 + 1 = d by omega]
        refine ⟨⟨a.val / 2, by omega⟩, Fin.ext (by change 2 * (a.val / 2) + 1 = a.val; omega)⟩
      · rintro ⟨i, rfl⟩
        change (2 * i.val + 1) % 2 = 1
        omega
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hmaps : ∀ j ∈ S, Quarter.index d (q j) ∈ O := by
    intro j hj
    have hne : (2 : Z) ^ (d - 1) * q j ≠ 0 := (Finset.mem_filter.mp hj).2
    rw [← reconstruct hd (q j) (hg j)] at hne
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, odd_of_pow_ne_zero hd1 hd _ hne⟩
  by_contra hall
  have hle : ∀ a ∈ O, (S.filter fun j => Quarter.index d (q j) = a).card ≤ K := by
    intro a ha
    have hnot : ¬ K + 1 ≤ (Letters.places q (point d hd a)).card := fun hc =>
      hall ⟨a, (Finset.mem_filter.mp ha).2, hc⟩
    have hsub : (S.filter fun j => Quarter.index d (q j) = a) ⊆
        Letters.places q (point d hd a) := by
      intro j hj
      obtain ⟨_, heq⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← heq, reconstruct hd (q j) (hg j)]
    have hc := Finset.card_le_card hsub
    omega
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  have hsum : S.card ≤ ∑ _ ∈ O, K := by
    rw [hpart]
    exact Finset.sum_le_sum hle
  rw [Finset.sum_const, smul_eq_mul, hcardO] at hsum
  have hSc : S.card = (Sparse.supp (fun j => (2 : Z) ^ (d - 1) * q j)).card := rfl
  omega

theorem copies_one {d n m : ℕ} (hd : d ≤ 16) (q : Tuple n) (a : C d) (v : Fin n → C d)
    (ha : odd a) (hv : ∀ j, q j = point d hd (a * v j))
    (hc : m + 1 ≤ (Letters.places q (point d hd a)).card) :
    m ≤ (List.ofFn v).tail.count (1 : C d) := by
  have hmul_inj : Function.Injective (fun x : C d => point d hd (a * x)) := by
    obtain ⟨b, hb⟩ := undo a ha
    intro x y h
    have he := point_injective d hd h
    rw [← one_mul x, ← one_mul y, ← hb, mul_comm a b, mul_assoc, mul_assoc, he]
  have hplaces : Letters.places q (point d hd a) = Finset.univ.filter fun j : Fin n => v j = 1 := by
    ext j
    simp only [Letters.places, Finset.mem_filter, Finset.mem_univ, true_and, hv j]
    constructor
    · intro h; exact hmul_inj (by dsimp only; rwa [mul_one])
    · intro h; rw [h, mul_one]
  have hcnt : (List.ofFn v).count (1 : C d) = (Finset.univ.filter fun j : Fin n => v j = 1).card := by
    clear q hv hplaces hc
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ, List.count_cons, Fin.card_filter_univ_succ, ih]
      by_cases h0 : v 0 = 1
      · simp [h0, Nat.add_comm]
      · simp [h0]
  rw [hplaces, ← hcnt] at hc
  cases hL : List.ofFn v with
  | nil => rw [hL] at hc; simp at hc
  | cons x xs =>
    rw [hL, List.count_cons] at hc
    simp only [List.tail_cons]
    by_cases hx : x = 1 <;> simp [hx] at hc <;> omega

end Circuit.PostLow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

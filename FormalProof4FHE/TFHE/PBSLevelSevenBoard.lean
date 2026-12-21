module
public import FormalProof4FHE.TFHE.PBSLevelSevenPack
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
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 20000

def stepRows (a : ℕ) (rows : List ℕ) : List ℕ :=
  let na := (128 - (a % 128)) % 128
  let vrows := rotList a rows
  rows.zipWith (fun s sv => s + rotRow a s + rotRow na s + sv) vrows

def runRows (a : ℕ) (init : List ℕ) : ℕ → List ℕ
  | 0 => init
  | r + 1 => stepRows a (runRows a init r)

def initRows : List ℕ := 1 :: List.replicate 127 0

def pack16 : List ℕ → ℕ
  | [] => 0
  | r :: rs => r + ((pack16 rs) <<< block128)

structure Chunks8 where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ

def rowsToChunks8 (rs : List ℕ) : Chunks8 :=
  let r1 := rs.drop 16
  let r2 := r1.drop 16
  let r3 := r2.drop 16
  let r4 := r3.drop 16
  let r5 := r4.drop 16
  let r6 := r5.drop 16
  let r7 := r6.drop 16
  ⟨pack16 (rs.take 16), pack16 (r1.take 16), pack16 (r2.take 16), pack16 (r3.take 16),
   pack16 (r4.take 16), pack16 (r5.take 16), pack16 (r6.take 16), pack16 (r7.take 16)⟩

def getChunk8 (mask48 : ℕ) (cs : Chunks8) (x y : ℕ) : ℕ :=
  let sub :=
    if y < 64 then
      if y < 32 then (if y < 16 then cs.c0 else cs.c1)
      else (if y < 48 then cs.c2 else cs.c3)
    else
      if y < 96 then (if y < 80 then cs.c4 else cs.c5)
      else (if y < 112 then cs.c6 else cs.c7)
  (sub >>> (block128 * (y % 16) + 48 * x)) &&& mask48

def eval3Chunk (mask48 : ℕ) (cs : Chunks8) (H8 : List (ℕ × ℕ × ℕ)) (c : ℕ) : ℕ :=
  H8.foldl (fun acc (u, v, w) =>
    acc + w * getChunk8 mask48 cs ((c * u) % 128) ((c * v) % 128)) 0

def packGrid (F : C → C → ℕ) : List ℕ :=
  List.ofFn fun y : C => packBase (2^48) (List.ofFn fun x : C => F x y)

theorem zipWith_ofFn {α β γ : Type} {n : ℕ} (f : α → β → γ)
    (g1 : Fin n → α) (g2 : Fin n → β) :
    (List.ofFn g1).zipWith f (List.ofFn g2) = List.ofFn (fun i => f (g1 i) (g2 i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.ofFn_succ, ih]

theorem packBase_add_ofFn (g1 g2 : C → ℕ) :
    packBase (2^48) (List.ofFn g1) + packBase (2^48) (List.ofFn g2) =
      packBase (2^48) (List.ofFn fun x => g1 x + g2 x) := by
  rw [←packBase_zipAdd (2^48) _ _ (by simp only [List.length_ofFn]), zipWith_ofFn]

theorem initRows_eq : initRows = packGrid (fun x y => paths [] (x, y)) := by
  decide +kernel

theorem stepRows_pack (a : C) (L : List C) (hL : ∀ x y : C, paths L (x, y) < 2^48) :
    stepRows a.val (packGrid (fun x y => paths L (x, y))) =
      packGrid (fun x y => paths (a :: L) (x, y)) := by
  have hna : (128 - (a.val % 128)) % 128 = (-a).val :=
    (by decide +kernel : ∀ a : C, (128 - (a.val % 128)) % 128 = (-a).val) a
  unfold stepRows
  dsimp only
  rw [hna, packGrid, rotList_ofFn, zipWith_ofFn]
  unfold packGrid
  refine congrArg List.ofFn ?_
  funext y
  rw [rotRow_pack a _ (fun x => hL x y), rotRow_pack (-a) _ (fun x => hL x y),
    packBase_add_ofFn, packBase_add_ofFn, packBase_add_ofFn]
  refine congrArg (packBase (2^48)) (congrArg List.ofFn ?_)
  funext x
  dsimp only
  rw [paths, Fin.sum_univ_four,
    show mark a 0 = (0, a) from rfl, show mark a 1 = (a, 0) from rfl,
    show mark a 2 = (0, 0) from rfl, show mark a 3 = (-a, 0) from rfl]
  simp only [Prod.mk_sub_mk, sub_zero, sub_neg_eq_add]
  omega

theorem paths_le_step {L : List C} {B : ℕ} (h : ∀ z : Pos, paths L z ≤ B)
    (a : C) (z : Pos) : paths (a :: L) z ≤ 4 * B := by
  rw [paths, Fin.sum_univ_four]
  have h0 := h (z - mark a 0)
  have h1 := h (z - mark a 1)
  have h2 := h (z - mark a 2)
  have h3 := h (z - mark a 3)
  omega

theorem paths_le_append : ∀ (L1 : List C) {L2 : List C} {B : ℕ},
    (∀ z, paths L2 z ≤ B) → ∀ z, paths (L1 ++ L2) z ≤ 4 ^ L1.length * B
  | [], _, _, h, z => by simpa using h z
  | a :: L1, L2, B, h, z => by
    simp only [List.cons_append, List.length_cons, pow_succ']
    calc paths (a :: (L1 ++ L2)) z
      _ ≤ 4 * (4 ^ L1.length * B) := paths_le_step (paths_le_append L1 h) a z
      _ = 4 * 4 ^ L1.length * B := (mul_assoc _ _ _).symm

theorem mark_minus1_inj :
    ∀ i j : Letters.Alphabet, mark (-1 : C) i = mark (-1 : C) j → i = j := by
  decide +kernel

theorem paths_minus1_le (z : Pos) : paths [(-1 : C)] z ≤ 1 := by
  rw [paths]
  by_cases hex : ∃ i : Letters.Alphabet, z - mark (-1 : C) i = 0
  · obtain ⟨i0, hi0⟩ := hex
    rw [Finset.sum_eq_single i0]
    · simp [paths, hi0]
    · intro j _ hj
      have hne : z - mark (-1 : C) j ≠ 0 := fun h =>
        hj (mark_minus1_inj j i0 (by
          have h1 : mark (-1 : C) j = z := sub_eq_zero.mp h |>.symm
          have h2 : mark (-1 : C) i0 = z := sub_eq_zero.mp hi0 |>.symm
          exact h1.trans h2.symm))
      simp [paths, hne]
    · intro h
      exact False.elim (h (Finset.mem_univ i0))
  · have hex' : ∀ i : Letters.Alphabet, z - mark (-1 : C) i ≠ 0 := fun i hi => hex ⟨i, hi⟩
    rw [Finset.sum_eq_zero fun i _ => by simp [paths, hex' i]]
    exact Nat.zero_le 1

theorem paths_prefix_lt (P : List C) (hP : P.length ≤ 23) (x y : C) :
    paths (P ++ [(-1 : C)]) (x, y) < 2^48 := by
  have h1 := paths_le_append P paths_minus1_le (x, y)
  have h2 : 4 ^ P.length * 1 ≤ 4 ^ 23 := by
    rw [mul_one]
    exact Nat.pow_le_pow_right (by decide) hP
  exact lt_of_le_of_lt (h1.trans h2) (by decide)

theorem runRows_pack : ∀ (k : ℕ) (a : C) (L : List C),
    (∀ j < k, ∀ x y : C, paths (List.replicate j a ++ L) (x, y) < 2^48) →
    runRows a.val (packGrid (fun x y => paths L (x, y))) k =
      packGrid (fun x y => paths (List.replicate k a ++ L) (x, y))
  | 0, _, _, _ => rfl
  | k + 1, a, L, h => by
    rw [runRows, runRows_pack k a L (fun j hj => h j (by omega)),
      stepRows_pack a _ (h k (Nat.lt_succ_self k)), List.replicate_succ, List.cons_append]

def convRows (b : ℕ) : List ℕ :=
  let b4 := runRows 1 (runRows 127 initRows 4) 4
  runRows b (runRows ((128 - b) % 128) b4 8) 8

theorem convRows_eq (b : Fin 65) :
    convRows b.val = packGrid (fun x y => paths (row 8 (lift65 b) ++ row 4 1) (x, y)) := by
  let cb := lift65 b
  have hnb : (128 - b.val) % 128 = (-cb).val :=
    (by decide +kernel : ∀ b : Fin 65, (128 - b.val) % 128 = (-(lift65 b)).val) b
  unfold convRows
  dsimp only
  rw [initRows_eq, hnb]
  change runRows cb.val
    (runRows (-cb).val
      (runRows (1 : C).val
        (runRows (-1 : C).val (packGrid (fun x y => paths [] (x, y))) 4) 4) 8) 8 =
    packGrid (fun x y => paths (row 8 cb ++ row 4 1) (x, y))
  have hr1 : runRows (-1 : C).val (packGrid (fun x y => paths [] (x, y))) 4 =
      packGrid (fun x y => paths (List.replicate 4 (-1 : C)) (x, y)) := by
    have h := runRows_pack 4 (-1 : C) [] fun j hj x y => by
      cases j with
      | zero => simp [paths]; split <;> decide
      | succ j' =>
        have heq : List.replicate (j' + 1) (-1 : C) ++ [] =
            List.replicate j' (-1 : C) ++ [(-1 : C)] := by
          rw [List.append_nil, List.replicate_succ']
        rw [heq]
        exact paths_prefix_lt _ (by simp; omega) x y
    simpa using h
  rw [hr1]
  have hr2 : runRows (1 : C).val
      (packGrid (fun x y => paths (List.replicate 4 (-1 : C)) (x, y))) 4 =
      packGrid (fun x y => paths (row 4 1) (x, y)) := by
    refine runRows_pack 4 1 (List.replicate 4 (-1 : C)) fun j hj x y => ?_
    have heq : List.replicate j (1 : C) ++ List.replicate 4 (-1 : C) =
        (List.replicate j (1 : C) ++ List.replicate 3 (-1 : C)) ++ [(-1 : C)] := by
      rw [List.append_assoc]; rfl
    rw [heq]
    exact paths_prefix_lt _ (by simp; omega) x y
  rw [hr2]
  have h4eq : row 4 (1 : C) = (List.replicate 4 1 ++ List.replicate 3 (-1)) ++ [(-1 : C)] := by
    unfold row; rw [List.append_assoc]; rfl
  have hr3 : runRows (-cb).val (packGrid (fun x y => paths (row 4 1) (x, y))) 8 =
      packGrid (fun x y => paths (List.replicate 8 (-cb) ++ row 4 1) (x, y)) := by
    refine runRows_pack 8 (-cb) (row 4 1) fun j hj x y => ?_
    rw [h4eq, ←List.append_assoc]
    exact paths_prefix_lt _ (by simp; omega) x y
  rw [hr3]
  have hr4 : runRows cb.val
      (packGrid (fun x y => paths (List.replicate 8 (-cb) ++ row 4 1) (x, y))) 8 =
      packGrid (fun x y => paths (row 8 cb ++ row 4 1) (x, y)) := by
    have hcat : List.replicate 8 cb ++ (List.replicate 8 (-cb) ++ row 4 1) = row 8 cb ++ row 4 1 := by
      unfold row; rw [List.append_assoc]
    rw [←hcat]
    refine runRows_pack 8 cb (List.replicate 8 (-cb) ++ row 4 1) fun j hj x y => ?_
    rw [h4eq, ←List.append_assoc, ←List.append_assoc]
    exact paths_prefix_lt _ (by simp; omega) x y
  exact hr4

theorem pack16_eq : ∀ (rs : List ℕ), pack16 rs = packBase (2^block128) rs
  | [] => rfl
  | r :: rs => by
    simp only [pack16, pack16_eq rs, packBase, Nat.shiftLeft_eq, mul_comm]

theorem div_mod_subdigit (n a x : ℕ) (hx : x < 128) :
    (n / 2^(block128 * a + 48 * x)) % 2^48 =
      (((n / (2^block128)^a) % 2^block128) / (2^48)^x) % 2^48 := by
  have hpow1 : 2^(block128 * a + 48 * x) = (2^block128)^a * (2^48)^x := by
    rw [pow_add, ←pow_mul, ←pow_mul]
  rw [hpow1, ←Nat.div_div_eq_div_mul]
  let q := n / (2^block128)^a
  change (q / (2^48)^x) % 2^48 = ((q % 2^block128) / (2^48)^x) % 2^48
  have hq : q = q % 2^block128 + 2^block128 * (q / 2^block128) := (Nat.mod_add_div q _).symm
  have hsplit : 2^block128 = (2^48)^x * (2^48 * (2^48)^(127 - x)) := by
    rw [←pow_succ', ←pow_add, ←pow_mul]
    refine congrArg (2 ^ ·) ?_
    unfold block128
    omega
  have hq2 : q = q % 2^block128 + (2^48)^x * (2^48 * ((2^48)^(127 - x) * (q / 2^block128))) := by
    conv_lhs => rw [hq]
    rw [hsplit]
    ring
  conv_lhs => rw [hq2]
  rw [Nat.add_mul_div_left _ _ (pow_pos (Nat.two_pow_pos 48) x), Nat.add_mul_mod_self_left]

theorem getChunk8_packGrid (F : C → C → ℕ) (hF : ∀ x y : C, F x y < 2^48) (x y : C) :
    getChunk8 ((1 <<< 48) - 1) (rowsToChunks8 (packGrid F)) x.val y.val = F x y := by
  unfold getChunk8
  have hsub : (if y.val < 64 then
      if y.val < 32 then (if y.val < 16 then (rowsToChunks8 (packGrid F)).c0 else (rowsToChunks8 (packGrid F)).c1)
      else (if y.val < 48 then (rowsToChunks8 (packGrid F)).c2 else (rowsToChunks8 (packGrid F)).c3)
    else
      if y.val < 96 then (if y.val < 80 then (rowsToChunks8 (packGrid F)).c4 else (rowsToChunks8 (packGrid F)).c5)
      else (if y.val < 112 then (rowsToChunks8 (packGrid F)).c6 else (rowsToChunks8 (packGrid F)).c7)) =
      pack16 (((packGrid F).drop (16 * (y.val / 16))).take 16) := by
    have hy : y.val < 128 := y.isLt
    by_cases h64 : y.val < 64
    · by_cases h32 : y.val < 32
      · by_cases h16 : y.val < 16
        · have hq : y.val / 16 = 0 := by omega
          simp only [h64, h32, h16, ↓reduceIte, hq, Nat.mul_zero, List.drop_zero, rowsToChunks8]
        · have hq : y.val / 16 = 1 := by omega
          simp only [h64, h32, h16, ↓reduceIte, hq, Nat.mul_one, rowsToChunks8]
      · by_cases h48 : y.val < 48
        · have hq : y.val / 16 = 2 := by omega
          simp only [h64, h32, h48, ↓reduceIte, hq, rowsToChunks8, List.drop_drop]
        · have hq : y.val / 16 = 3 := by omega
          simp only [h64, h32, h48, ↓reduceIte, hq, rowsToChunks8, List.drop_drop]
    · by_cases h96 : y.val < 96
      · by_cases h80 : y.val < 80
        · have hq : y.val / 16 = 4 := by omega
          simp only [h64, h96, h80, ↓reduceIte, hq, rowsToChunks8, List.drop_drop]
        · have hq : y.val / 16 = 5 := by omega
          simp only [h64, h96, h80, ↓reduceIte, hq, rowsToChunks8, List.drop_drop]
      · by_cases h112 : y.val < 112
        · have hq : y.val / 16 = 6 := by omega
          simp only [h64, h96, h112, ↓reduceIte, hq, rowsToChunks8, List.drop_drop]
        · have hq : y.val / 16 = 7 := by omega
          simp only [h64, h96, h112, ↓reduceIte, hq, rowsToChunks8, List.drop_drop]
  dsimp only
  rw [hsub, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    div_mod_subdigit _ _ _ x.isLt, pack16_eq]
  let cl := ((packGrid F).drop (16 * (y.val / 16))).take 16
  have hcl_lt : ∀ r ∈ cl, r < 2^block128 := by
    intro r hr
    have hmem : r ∈ packGrid F := List.mem_of_mem_drop (List.mem_of_mem_take hr)
    obtain ⟨y', rfl⟩ := List.mem_ofFn.mp hmem
    have hlt := packBase_lt (Nat.two_pow_pos 48) (L := List.ofFn fun x' : C => F x' y')
      (fun d hd => by obtain ⟨x', rfl⟩ := List.mem_ofFn.mp hd; exact hF x' y')
    rw [List.length_ofFn, ←pow_mul] at hlt
    exact hlt
  have hcl_len : y.val % 16 < cl.length := by
    have hy : y.val < 128 := y.isLt
    simp only [cl, packGrid, List.length_take, List.length_drop, List.length_ofFn]
    omega
  rw [packBase_get (Nat.two_pow_pos block128) hcl_lt (y.val % 16) hcl_len]
  have hget_row : cl[y.val % 16] = packBase (2^48) (List.ofFn fun x' : C => F x' y) := by
    simp only [cl, List.getElem_take, List.getElem_drop, packGrid, List.getElem_ofFn]
    refine congrArg (fun idx : C => packBase (2^48) (List.ofFn fun x' : C => F x' idx)) ?_
    apply Fin.ext
    exact Nat.div_add_mod y.val 16
  rw [hget_row, packBase_get (Nat.two_pow_pos 48)
    (fun d hd => by obtain ⟨x', rfl⟩ := List.mem_ofFn.mp hd; exact hF x' y)
    x.val (by rw [List.length_ofFn]; exact x.isLt), List.getElem_ofFn]

theorem exact_eval3 (b c : Fin 65) :
    eval3Chunk ((1 <<< 48) - 1) (rowsToChunks8 (convRows b.val)) half8 c.val =
      paths (row 4 1 ++ row 8 (lift65 b) ++ row 8 (lift65 c)) 0 := by
  let cb := lift65 b
  let cc := lift65 c
  have h4eq : row 4 (1 : C) = (List.replicate 4 1 ++ List.replicate 3 (-1)) ++ [(-1 : C)] := by
    unfold row; rw [List.append_assoc]; rfl
  have hF : ∀ x y : C, paths (row 8 cb ++ row 4 1) (x, y) < 2^48 := by
    intro x y
    rw [h4eq, ←List.append_assoc]
    exact paths_prefix_lt _ (by unfold row; simp) x y
  rw [convRows_eq b]
  unfold eval3Chunk
  let f : Pos → ℕ := fun w => paths (row 8 cb ++ row 4 1) (dil cc w)
  have hstep : (fun acc (p : ℕ × ℕ × ℕ) =>
      acc + p.2.2 * getChunk8 ((1 <<< 48) - 1)
        (rowsToChunks8 (packGrid (fun x y => paths (row 8 cb ++ row 4 1) (x, y))))
        ((c.val * p.1) % 128) ((c.val * p.2.1) % 128)) =
      (fun acc (p : ℕ × ℕ × ℕ) =>
        acc + p.2.2 * f (⟨p.1 % 128, by omega⟩, ⟨p.2.1 % 128, by omega⟩)) := by
    funext acc p
    rcases p with ⟨u, v, wt⟩
    have hxu : (c.val * u) % 128 = (cc * (⟨u % 128, by omega⟩ : C)).val := by
      simp [cc, lift65, Fin.mul_def, Nat.mul_mod]
    have hyv : (c.val * v) % 128 = (cc * (⟨v % 128, by omega⟩ : C)).val := by
      simp [cc, lift65, Fin.mul_def, Nat.mul_mod]
    rw [hxu, hyv, getChunk8_packGrid _ hF]
    rfl
  have hfold : List.foldl (fun acc (p : ℕ × ℕ × ℕ) =>
      acc + p.2.2 * getChunk8 ((1 <<< 48) - 1)
        (rowsToChunks8 (packGrid (fun x y => paths (row 8 cb ++ row 4 1) (x, y))))
        ((c.val * p.1) % 128) ((c.val * p.2.1) % 128)) 0 half8 =
      List.foldl (fun acc (p : ℕ × ℕ × ℕ) =>
        acc + p.2.2 * f (⟨p.1 % 128, by omega⟩, ⟨p.2.1 % 128, by omega⟩)) 0 half8 :=
    congrArg (fun g => List.foldl g 0 half8) hstep
  rw [hfold]
  have hf_symm : ∀ w : Pos, f (-w) = f w := by
    intro w
    dsimp only [f]
    rw [map_neg, ←reverse_sign (row 8 cb ++ row 4 1) (dil cc w)]
    have hop : (row 8 cb ++ row 4 1).Perm (opposite (row 8 cb ++ row 4 1)) := by
      rw [opposite, List.map_append]
      exact (row_opposite 8 cb).symm.append (row_opposite 4 1).symm
    exact perm (-(dil cc w)) hop
  rw [half8_sum_eq f hf_symm]
  have hmap : row 8 cc = (row 8 1).map (cc * ·) := by simp [row]
  have hp : (row 4 1 ++ row 8 cb ++ row 8 cc).Perm (row 8 cc ++ (row 8 cb ++ row 4 1)) := by
    refine List.Perm.trans ?_ List.perm_append_comm
    exact (List.perm_append_comm).append_right (row 8 cc)
  rw [perm 0 hp, hmap, weighted]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [zero_sub, ←hf_symm w]
  dsimp only [f]
  rw [map_neg]

def M1_cap : ℕ := 456928196201753990583
def M2_cap : ℕ := 1198529070519565139538

def adj1List : List ℕ := [0, 0, 1152853319853538304, 2305834213120670720, 4611686018427386880, 18446744073709549824, 16140901064495853312, 18446744073709534720, 17293822569102638176, 18446744073709287616, 17870283321405075932, 18446744073703252988, 18158513663172921276, 18444491449161453564, 18302615690688798588, 18302628884559839228, 18374404989662297852, 18410715259510259708, 18392700672021757436, 18392700397142933500, 18428719779591748604, 9214334051267115004, 9214334051259774972, 18158302556936204284, 18439707199165951996, 18438862774109986812, 18429855299977338876, 18420848375348854780, 18229436594656362492, 18014389711509897212, 8069887565651476476, 4611404510164615160, 4611395714071592952, 4611404510164615160, 8070309728187449340, 18158302471057829884, 18320572674880045052, 18392700397143982076, 18439952527756091388, 18443364449843666940, 18446427964115517436, 18446604435732824056, 9079187579540062200, 9079187574438739952, 18446674804470710264, 18446605260366544888, 18446495480994070524, 18446251440952311804, 18445757796730208252, 18444773747798835196, 18438299274149101564, 18438861949476265980, 18429855299977347068, 18415218876244557820, 18383693472631881724, 18320643077983830012, 18194542425588826108, 17942327720499167228, 17437937722273558524, 16429131440647568380, 576460734049812216, 1152921504606846896, 1152921489574461408, 1152908277175025632, 0]
def adj2List : List ℕ := [0, 4609401228969901952, 9223372036854775744, 36893488147419103200, 36893488147419103200, 36893488147419103192, 36893488147419103164, 36893488147419103102, 36893488147419102974, 36893488147419102718, 36893488147419102206, 36893488147419101182, 36893488147419099134, 36893488147419095038, 36893488147419086846, 36893488147419070462, 18446744069414518782, 36893488147418972158, 36857459350399877118, 36893488147418578942, 36893488147418054654, 18446735277614432254, 18446744073705357310, 36893488147410714622, 36893488147402326014, 36891236347504754686, 36886732747877384190, 36893488147284885502, 36893488147150667774, 36893488146882232318, 36893488146345361406, 18446744067267100670, 9223090546845614076, 18446744060824649726, 36893488130239234046, 36893488113059364862, 36893488078699626494, 36893488009980149758, 36893487872541196286, 36893487597663289342, 36893487047907475454, 36893472754256314364, 18446711088360718332, 18446711088358621180, 36893457361093525500, 36893452963047014398, 36893417778674925566, 36893347409930747902, 18446462594437873662, 36892925197465681918, 36892362247512260606, 36886732747877384188, 36886732747910938622, 36884480948164362238, 36875473748909621246, 36857459350399877118, 36821430553381175294, 36749372959343247358, 36605257771267391486, 36317027395115679742, 35740566642812256254, 34587645138205409278, 4611686018427387900, 4611686014132420600, 4611391334272401400]

def adj1 (b : Fin 65) : ℕ := adj1List.getD b.val 0
def adj2 (b : Fin 65) : ℕ := adj2List.getD b.val 0

def good65_1 (b c : Fin 65) : Bool := (adj1 b).testBit c.val
def good65_2 (b c : Fin 65) : Bool := (adj2 b).testBit c.val

def good1 (b c : C) : Bool := good65_1 (fold b) (fold c)
def good2 (b c : C) : Bool := good65_2 (fold b) (fold c)

theorem good65_1_symm : ∀ b c : Fin 65, good65_1 b c = good65_1 c b := by decide +kernel
theorem good65_2_symm : ∀ b c : Fin 65, good65_2 b c = good65_2 c b := by decide +kernel
theorem good65_1_irrefl : ∀ b : Fin 65, good65_1 b b = false := by decide +kernel
theorem good65_2_irrefl : ∀ b : Fin 65, good65_2 b b = false := by decide +kernel

theorem good1_symm (b c : C) : good1 b c = good1 c b := good65_1_symm (fold b) (fold c)
theorem good2_symm (b c : C) : good2 b c = good2 c b := good65_2_symm (fold b) (fold c)
theorem good1_irrefl (b : C) : good1 b b = false := good65_1_irrefl (fold b)
theorem good2_irrefl (b : C) : good2 b b = false := good65_2_irrefl (fold b)

theorem tree1_ok : verifyTree good65_1 masks1 tree1 (fun _ => false) (fun _ => true) = true := by
  decide +kernel

theorem tree2_ok : verifyTree good65_2 masks2 tree2 (fun _ => false) (fun _ => true) = true := by
  decide +kernel

def checkRows (start len : ℕ) : Bool :=
  let mask48 := (1 <<< 48) - 1
  let b4 := runRows 1 (runRows 127 initRows 4) 4
  let H8 := half8
  (List.range len).all fun db =>
    let b := start + db
    let a1 := adj1List.getD b 0
    let a2 := adj2List.getD b 0
    let rs := runRows b (runRows ((128 - b) % 128) b4 8) 8
    let cs := rowsToChunks8 rs
    (List.range (65 - b)).all fun dc =>
      let c := b + dc
      let g1 := a1.testBit c
      let g2 := a2.testBit c
      if !(g1 || g2) then true
      else
        let v := eval3Chunk mask48 cs H8 c
        (!g1 || decide (v ≤ M1_cap)) && (!g2 || decide (v ≤ M2_cap))
end Circuit.LevelSeven
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

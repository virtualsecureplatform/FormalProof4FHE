module
public import FormalProof4FHE.TFHE.PBSFringeWideCertLF
public import FormalProof4FHE.TFHE.PBSFringeWideTariff
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.FringeWide
open Double Triple.Dormant Fiber Smooth Rectangle Exposure

/-!
# Core analytic and algebraic primitives for `PBSFringeWide` Legendre-Fenchel branches

1. Fourth root `qrt x := √(√x)` and 5-line `L^4` Legendre-Fenchel bound `lfFactor_le_l4` at `B = qrt (1/2)`.
2. Finite layer-cake extension `offers_nonneg` of `Seam.offers` to nonnegative real functions.
3. Single-exposure (`2^10`) and double-exposure (`2^20`) Cauchy-Schwarz transfer lemmas using `norm2 ≤ 2^4`.
4. Exact `ZMod 2` digit Walsh identities (`hat1_eq`, `T2_eq`, `M3_eq`, `Mr3_eq`).
5. Exact `3×3` `Sym^4` 7-digit word identity (`sym4_word_eq`).
6. General `4`-state `2+2+2+1` subspace chain Legendre-Fenchel bound (`chain2221_subspace_lf_bound`).
-/

/-! ## Section 1: Elementary fourth root `qrt` and `L^4` Legendre-Fenchel bound -/

def qrt (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

theorem qrt_nonneg (x : ℝ) : 0 ≤ qrt x :=
  Real.sqrt_nonneg _

theorem qrt_pos {x : ℝ} (hx : 0 < x) : 0 < qrt x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)

theorem qrt_pow_four {x : ℝ} (hx : 0 ≤ x) : (qrt x) ^ 4 = x := by
  unfold qrt
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx]

theorem qrt_pow_four_cancel {x : ℝ} (hx : 0 ≤ x) : qrt (x ^ 4) = x := by
  unfold qrt
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg x), Real.sqrt_sq hx]

theorem qrt_le_qrt {x y : ℝ} (h : x ≤ y) : qrt x ≤ qrt y :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

theorem qrt_mul {x y : ℝ} (hx : 0 ≤ x) : qrt (x * y) = qrt x * qrt y := by
  unfold qrt
  rw [Real.sqrt_mul hx, Real.sqrt_mul (Real.sqrt_nonneg x)]

theorem qrt_div {x y : ℝ} (hx : 0 ≤ x) : qrt (x / y) = qrt x / qrt y := by
  unfold qrt
  rw [Real.sqrt_div hx, Real.sqrt_div (Real.sqrt_nonneg x)]

theorem qrt_le_of_le_pow_four {x r : ℝ} (hr : 0 ≤ r) (h : x ≤ r ^ 4) : qrt x ≤ r :=
  (qrt_le_qrt h).trans_eq (qrt_pow_four_cancel hr)

theorem qrt_half_lt_one : qrt (1 / 2 : ℝ) ≤ 1 :=
  qrt_le_of_le_pow_four (by norm_num) (by norm_num)

/-- Five-line `L^4` Legendre-Fenchel bound at `B = qrt (1/2)`:
`((1/2^k ∑_{x ∈ S} h x) / B^k)^4 ≤ ∑_{all x} h(x)^4`. -/
theorem lfFactor_le_l4 {β : Type*} [Fintype β] [DecidableEq β]
    (h : (β → ZMod 2) → ℝ) (hh : ∀ x, 0 ≤ h x) :
    lfFactor (qrt (1 / 2)) h ≤ qrt (∑ x : β → ZMod 2, h x ^ 4) := by
  open scoped Classical in
  unfold lfFactor
  refine Finset.sup'_le _ _ fun k _ => ?_
  have hB : 0 < qrt (1 / 2) := qrt_pos (by norm_num)
  rw [div_le_iff₀ (pow_pos hB k)]
  refine topAvg_le h k (mul_nonneg (qrt_nonneg _) (pow_nonneg hB.le k)) fun S hS => ?_
  have hcard : (S.card : ℝ) = (2 ^ k : ℝ) := by exact_mod_cast hS
  have hcs1 : (∑ x ∈ S, h x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, h x ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) h
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using this
  have hcs2 : (∑ x ∈ S, h x ^ 2) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (h x ^ 2) ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun x => h x ^ 2)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using this
  have hpow4 : ((∑ x ∈ S, h x) / (2 ^ k : ℝ)) ^ 4 ≤
      (qrt (∑ x : β → ZMod 2, h x ^ 4) * qrt (1 / 2) ^ k) ^ 4 := by
    have hsum_le : ∑ x ∈ S, h x ^ 4 ≤ ∑ x : β → ZMod 2, h x ^ 4 :=
      Finset.sum_le_univ_sum_of_nonneg fun x => by positivity
    have h4 : (∑ x ∈ S, h x) ^ 4 ≤ ((2 ^ k : ℝ) ^ 3) * ∑ x : β → ZMod 2, h x ^ 4 := by
      have hsq1 : ((∑ x ∈ S, h x) ^ 2) ^ 2 ≤ ((S.card : ℝ) * ∑ x ∈ S, h x ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      have hsq2 : ((S.card : ℝ) * ∑ x ∈ S, h x ^ 2) ^ 2 ≤
          (S.card : ℝ) ^ 3 * ∑ x ∈ S, h x ^ 4 := by
        calc ((S.card : ℝ) * ∑ x ∈ S, h x ^ 2) ^ 2
            = (S.card : ℝ) ^ 2 * (∑ x ∈ S, h x ^ 2) ^ 2 := by ring
          _ ≤ (S.card : ℝ) ^ 2 * ((S.card : ℝ) * ∑ x ∈ S, (h x ^ 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
          _ = (S.card : ℝ) ^ 3 * ∑ x ∈ S, h x ^ 4 := by
              have hcongr : ∑ x ∈ S, (h x ^ 2) ^ 2 = ∑ x ∈ S, h x ^ 4 :=
                Finset.sum_congr rfl fun x _ => by ring
              rw [hcongr]; ring
      calc (∑ x ∈ S, h x) ^ 4 = ((∑ x ∈ S, h x) ^ 2) ^ 2 := by ring
        _ ≤ (S.card : ℝ) ^ 3 * ∑ x ∈ S, h x ^ 4 := hsq1.trans hsq2
        _ ≤ (2 ^ k : ℝ) ^ 3 * ∑ x : β → ZMod 2, h x ^ 4 := by
            rw [hcard]
            exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have hq4 : (qrt (1 / 2 : ℝ) ^ k) ^ 4 = (1 / 2 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 4, pow_mul, qrt_pow_four (by norm_num)]
    rw [div_pow, mul_pow, qrt_pow_four (Finset.sum_nonneg fun _ _ => by positivity),
        hq4, one_div, inv_pow, div_le_iff₀ (by positivity)]
    calc (∑ x ∈ S, h x) ^ 4
        ≤ (2 ^ k : ℝ) ^ 3 * ∑ x : β → ZMod 2, h x ^ 4 := h4
      _ = (∑ x : β → ZMod 2, h x ^ 4) * ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k) ^ 4 := by
          field_simp
  have h1 := qrt_le_qrt hpow4
  rw [qrt_pow_four_cancel (div_nonneg (Finset.sum_nonneg fun x _ => hh x) (by positivity)),
      qrt_pow_four_cancel (mul_nonneg (qrt_nonneg _) (pow_nonneg hB.le k))] at h1
  exact h1

/-! ## Section 2: Layer-cake `offers_nonneg` and Cauchy-Schwarz exposure transfers -/

/-- Adjacent pairs in a `Pairwise (· ≤ ·)` list satisfy `p.1 ≤ p.2`. -/
private theorem zip_pairwise_le : ∀ (l : List ℝ), List.Pairwise (· ≤ ·) l →
    ∀ p ∈ l.zip l.tail, p.1 ≤ p.2
  | [], _, _, hp => by simp at hp
  | [_], _, _, hp => by simp at hp
  | a :: b :: rest, hpair, p, hp => by
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact (List.pairwise_cons.mp hpair).1 b (List.mem_cons_self ..)
    · exact zip_pairwise_le (b :: rest) (List.pairwise_cons.mp hpair).2 p hp'

/-- Finite layer-cake representation on any sorted list of real levels starting at `a`. -/
private theorem layer_cake_list : ∀ (l : List ℝ) (a x : ℝ),
    List.Pairwise (· ≤ ·) (a :: l) → x ∈ a :: l →
    x - a = ((a :: l).zip l).foldr (fun p acc => (p.2 - p.1) * flag (p.2 ≤ x) + acc) 0
  | [], a, x, _, hx => by
    simp only [List.mem_singleton] at hx
    subst hx; simp
  | b :: rest, a, x, hpair, hx => by
    have hab : a ≤ b := (List.pairwise_cons.mp hpair).1 b (List.mem_cons_self ..)
    have hpair' : List.Pairwise (· ≤ ·) (b :: rest) := (List.pairwise_cons.mp hpair).2
    simp only [List.zip_cons_cons, List.foldr_cons]
    rcases List.mem_cons.mp hx with hxa | hxb
    · subst hxa
      have h0 : ∀ p ∈ (b :: rest).zip rest, (p.2 - p.1) * flag (p.2 ≤ x) = 0 := by
        intro p hp
        have hmem1 : p.1 ∈ b :: rest := (List.of_mem_zip hp).1
        have hle12 : p.1 ≤ p.2 := zip_pairwise_le (b :: rest) hpair' p hp
        have hxa1 : x ≤ p.1 := by
          rcases List.mem_cons.mp hmem1 with rfl | hr
          · exact hab
          · exact hab.trans ((List.pairwise_cons.mp hpair').1 p.1 hr)
        by_cases hle : p.2 ≤ x
        · have heq : p.1 = p.2 := le_antisymm hle12 (hle.trans hxa1)
          rw [heq, sub_self, zero_mul]
        · rw [flag_false hle, mul_zero]
      have hfold0 : ∀ (ps : List (ℝ × ℝ)), (∀ p ∈ ps, (p.2 - p.1) * flag (p.2 ≤ x) = 0) →
          ps.foldr (fun p acc => (p.2 - p.1) * flag (p.2 ≤ x) + acc) 0 = 0 := by
        intro ps hps
        induction ps with
        | nil => rfl
        | cons q qs ih =>
          simp only [List.foldr_cons, hps q (List.mem_cons_self ..), zero_add]
          exact ih fun r hr => hps r (List.mem_cons_of_mem _ hr)
      rw [hfold0 _ h0, add_zero, sub_self]
      by_cases hba : b ≤ x
      · have heq : x = b := le_antisymm hab hba
        rw [heq, sub_self, zero_mul]
      · rw [flag_false hba, mul_zero]
    · have hbx : b ≤ x := by
        rcases List.mem_cons.mp hxb with rfl | hr
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpair').1 x hr
      rw [flag_true hbx, mul_one, ← layer_cake_list rest b x hpair' hxb]
      ring

/-- Finite existence of a sorted level list starting at `0` covering the range of `g`. -/
private theorem exists_level_list {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∃ rest : List ℝ, List.Pairwise (· ≤ ·) (0 :: rest) ∧ ∀ i, f i ∈ (0 : ℝ) :: rest := by
  classical
  let vals : Finset ℝ := insert 0 (Finset.univ.image f)
  let sorted : List ℝ := vals.sort (· ≤ ·)
  have hmem0 : (0 : ℝ) ∈ sorted := (Finset.mem_sort _).mpr (Finset.mem_insert_self _ _)
  have hpair : List.Pairwise (· ≤ ·) sorted := Finset.pairwise_sort vals (· ≤ ·)
  cases hsc : sorted with
  | nil => exact absurd (hsc ▸ hmem0) (List.not_mem_nil)
  | cons a0 rest =>
    rw [hsc] at hpair hmem0
    have ha0_le : a0 ≤ 0 := by
      rcases List.mem_cons.mp hmem0 with rfl | hr
      · exact le_rfl
      · exact (List.pairwise_cons.mp hpair).1 0 hr
    have ha0_ge : 0 ≤ a0 := by
      have hm : a0 ∈ vals := (Finset.mem_sort _).mp (hsc ▸ List.mem_cons_self ..)
      rcases Finset.mem_insert.mp hm with rfl | himg
      · exact le_rfl
      · rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
        exact hf i
    have ha0 : a0 = 0 := le_antisymm ha0_le ha0_ge
    subst ha0
    refine ⟨rest, hpair, fun i => ?_⟩
    rw [← hsc, Finset.mem_sort]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- Extend `Seam.offers` from predicates (`flag`) to arbitrary nonnegative real functions. -/
theorem offers_nonneg {ρ α : Type} [Fintype ρ] [Fintype α]
    (v : Exposure.Trace ρ) (a : ℕ) (F : Cell → RingTape → α → Space)
    (hf : Seam.offers v a F) (R : RingTape) (g : ρ → Space → ℝ)
    (hnn : ∀ z x, 0 ≤ g z x)
    (hmeas : ∀ z z' x, (∀ j < a, v.get R z j = v.get R z' j) → g z x = g z' x) :
    (𝔼 z, flag (v.ok R z a) * g z (v.get R z a)) ≤
      (1 / 8) * ∑ i, 𝔼 z, 𝔼 u, flag (v.ok R z a) * g z (F i R u) := by
  obtain ⟨rest, hpair, hmem⟩ := exists_level_list (fun p : ρ × Space => g p.1 p.2) (fun p => hnn p.1 p.2)
  have hlc : ∀ z x, g z x =
      ((0 :: rest).zip rest).foldr (fun p acc => (p.2 - p.1) * flag (p.2 ≤ g z x) + acc) 0 :=
    fun z x => by simpa only [sub_zero] using layer_cake_list rest 0 (g z x) hpair (hmem (z, x))
  have hstep_nn : ∀ p ∈ (0 :: rest).zip rest, 0 ≤ p.2 - p.1 := fun p hp =>
    sub_nonneg.mpr (zip_pairwise_le (0 :: rest) hpair p hp)
  have hflag_and : ∀ (P Q : Prop), flag P * flag Q = flag (P ∧ Q) := fun P Q => by
    by_cases hP : P <;> by_cases hQ : Q <;>
      simp only [flag, hP, hQ, and_true, and_false, ↓reduceIte, mul_one, mul_zero]
  have hfold_le : ∀ (ps : List (ℝ × ℝ)), (∀ p ∈ ps, 0 ≤ p.2 - p.1) →
      (𝔼 z, flag (v.ok R z a) * ps.foldr (fun p acc => (p.2 - p.1) * flag (p.2 ≤ g z (v.get R z a)) + acc) 0) ≤
      (1 / 8) * ∑ i, 𝔼 z, 𝔼 u, flag (v.ok R z a) *
        ps.foldr (fun p acc => (p.2 - p.1) * flag (p.2 ≤ g z (F i R u)) + acc) 0 := by
    intro ps hps
    induction ps with
    | nil => simp
    | cons p qs ih =>
      simp only [List.foldr_cons, mul_add, Finset.expect_add_distrib, Finset.sum_add_distrib]
      refine add_le_add ?_ (ih fun q hq => hps q (List.mem_cons_of_mem _ hq))
      have hdp : 0 ≤ p.2 - p.1 := hps p (List.mem_cons_self ..)
      have hLHS : (𝔼 z, flag (v.ok R z a) * ((p.2 - p.1) * flag (p.2 ≤ g z (v.get R z a)))) =
          (p.2 - p.1) * (𝔼 z, flag (v.ok R z a ∧ p.2 ≤ g z (v.get R z a))) := by
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun z _ => by
          rw [mul_left_comm, hflag_and]
      have hRHS : (1 / 8) * ∑ i, 𝔼 z, 𝔼 u, flag (v.ok R z a) * ((p.2 - p.1) * flag (p.2 ≤ g z (F i R u))) =
          (p.2 - p.1) * ((1 / 8) * ∑ i, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ p.2 ≤ g z (F i R u))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_expect, Finset.mul_expect, Finset.mul_expect]
        refine Finset.expect_congr rfl fun z _ => ?_
        rw [Finset.mul_expect, Finset.mul_expect, Finset.mul_expect]
        refine Finset.expect_congr rfl fun u _ => by
          rw [← hflag_and]; ring
      rw [hLHS, hRHS]
      refine mul_le_mul_of_nonneg_left ?_ hdp
      exact hf R (fun z x => p.2 ≤ g z x) (fun z z' x hh h => by rwa [← hmeas z z' x hh])
  have heqL : (𝔼 z, flag (v.ok R z a) * g z (v.get R z a)) =
      𝔼 z, flag (v.ok R z a) *
        ((0 :: rest).zip rest).foldr (fun p acc => (p.2 - p.1) * flag (p.2 ≤ g z (v.get R z a)) + acc) 0 :=
    Finset.expect_congr rfl fun z _ => congrArg (flag (v.ok R z a) * ·) (hlc z (v.get R z a))
  have heqR : (1 / 8) * ∑ i, 𝔼 z, 𝔼 u, flag (v.ok R z a) * g z (F i R u) =
      (1 / 8) * ∑ i, 𝔼 z, 𝔼 u, flag (v.ok R z a) *
        ((0 :: rest).zip rest).foldr (fun p acc => (p.2 - p.1) * flag (p.2 ≤ g z (F i R u)) + acc) 0 :=
    congrArg ((1 / 8 : ℝ) * ·) <| Finset.sum_congr rfl fun i _ =>
      Finset.expect_congr rfl fun z _ =>
        Finset.expect_congr rfl fun u _ => congrArg (flag (v.ok R z a) * ·) (hlc z (F i R u))
  rw [heqL, heqR]
  exact hfold_le _ hstep_nn

/-- Single-exposure Cauchy-Schwarz transfer (`2^10 * √B`) using `Seam.ready` (`norm2 ≤ 2^4`). -/
theorem blur_cs_single {ρ : Type} [Fintype ρ] [Nonempty ρ]
    (v : Exposure.Trace ρ) (a : ℕ) (ha : Seam.ready v a)
    (P Q : RingTape → ρ → Space → Prop)
    (hmeas : ∀ R z z' x, (∀ j < a, v.get R z j = v.get R z' j) → P R z x → P R z' x)
    (hwid : ∀ R z x, P R z x → ∀ d : Offset, Q R z (x + widen d))
    {B : ℝ} (hB0 : 0 ≤ B) (hQ : ∀ R z, (𝔼 y, flag (Q R z y)) ≤ B) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ P R z (v.get R z a))) ≤ 2 ^ 10 * Real.sqrt B := by
  obtain ⟨α, _, _, F, hf, _, hq⟩ := ha
  have h1 : (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ P R z (v.get R z a))) ≤
      (1 / 8) * ∑ i : Cell, 𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u)) := by
    rw [← Finset.expect_sum_comm, Finset.mul_expect]
    exact Finset.expect_le_expect fun R _ => hf R (P R) (hmeas R)
  refine h1.trans ?_
  have hcell (i : Cell) : (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u))) ≤
      2 ^ 2 * Real.sqrt B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hB0, show ((2 : ℝ) ^ 2) ^ 2 = 2 ^ 4 by norm_num]
    rw [Finset.expect_comm]
    refine (Smooth.square _).trans ?_
    refine Finset.expect_le Finset.univ_nonempty fun z _ => ?_
    have hts := Smooth.transfer_sq (F i)
      (fun R u => v.ok R z a ∧ P R z (F i R u))
      (fun R y => Q R z y)
      (fun R u hu d => hwid R z (F i R u) hu.2 d)
      (fun R => hQ R z)
    exact hts.trans (mul_le_mul_of_nonneg_right (hq i).light hB0)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcell i) (by norm_num)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

/-- Double-exposure Cauchy-Schwarz transfer (`2^20 * √(C * EΨ)`) for Case 4 (`c < b < a`). -/
theorem blur_cs_double {ρ : Type} [Fintype ρ] [Nonempty ρ]
    (v : Exposure.Trace ρ) (a b c : ℕ) (hba : b < a) (hcb : c < b)
    (ha : Seam.ready v a) (hb : Seam.ready v b)
    (P Q : RingTape → ρ → Space → Prop)
    (hmeas : ∀ R z z' x, (∀ j < a, v.get R z j = v.get R z' j) → P R z x → P R z' x)
    (hwid : ∀ R z x, P R z x → ∀ d : Offset, Q R z (x + widen d))
    (Ψ Ψwid : Space → ℝ) (hΨ0 : ∀ x, 0 ≤ Ψ x) (hΨw0 : ∀ x, 0 ≤ Ψwid x)
    (hΨwid : ∀ x (d : Offset), Ψ x ≤ Ψwid (x + widen d))
    {C EΨ : ℝ} (hC0 : 0 ≤ C) (hE0 : 0 ≤ EΨ)
    (hQ : ∀ R z, (𝔼 x, flag (Q R z x)) ≤ C * Ψ (v.get R z b - v.get R z c))
    (hE : (𝔼 y : Space, Ψwid y) ≤ EΨ) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ P R z (v.get R z a))) ≤ 2 ^ 20 * Real.sqrt (C * EΨ) := by
  obtain ⟨α, _, _, F, hf, _, hqf⟩ := ha
  obtain ⟨β, _, _, G, hg, _, hqg⟩ := hb
  have h1 : (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ P R z (v.get R z a))) ≤
      (1 / 8) * ∑ i : Cell, 𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u)) := by
    rw [← Finset.expect_sum_comm, Finset.mul_expect]
    exact Finset.expect_le_expect fun R _ => hf R (P R) (hmeas R)
  refine h1.trans ?_
  have hcell_a (i : Cell) :
      (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u))) ≤
        2 ^ 12 * Real.sqrt (C * EΨ) := by
    have hstep1 (R : RingTape) (z : ρ) :
        (𝔼 u, flag (v.ok R z a ∧ P R z (F i R u))) ≤
          Real.sqrt C * Real.sqrt (norm2 (F i R)) *
            (flag (v.ok R z b) * Real.sqrt (Ψ (v.get R z b - v.get R z c))) := by
      by_cases hok : v.ok R z a
      · have hokb : v.ok R z b := v.earlier R z a b hba hok
        rw [flag_true hokb, one_mul]
        have hta := Smooth.transfer_at (F i)
          (fun R u => v.ok R z a ∧ P R z (F i R u))
          (fun R x => Q R z x) R
          (fun u hu d => hwid R z (F i R u) hu.2 d)
        have hcs : (𝔼 x, density (F i R) x * flag (Q R z x)) ≤
            Real.sqrt (norm2 (F i R)) * Real.sqrt (C * Ψ (v.get R z b - v.get R z c)) := by
          apply le_of_sq_le_sq _ (by positivity)
          rw [mul_pow, Real.sq_sqrt (Smooth.norm_nonneg _),
              Real.sq_sqrt (mul_nonneg hC0 (hΨ0 _))]
          refine (Smooth.cauchy _ _).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (Smooth.norm_nonneg _)
          refine le_trans ?_ (hQ R z)
          refine Finset.expect_le_expect fun x _ => ?_
          unfold flag; split <;> norm_num
        refine (hta.trans hcs).trans_eq ?_
        rw [Real.sqrt_mul hC0]; ring
      · have h0 : ∀ u, flag (v.ok R z a ∧ P R z (F i R u)) = 0 :=
          fun u => flag_false (fun h => hok h.1)
        simp only [h0, Fintype.expect_const]
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (mul_nonneg (flag_nonneg _) (Real.sqrt_nonneg _))
    have hstep2 (R : RingTape) :
        (𝔼 z, flag (v.ok R z b) * Real.sqrt (Ψ (v.get R z b - v.get R z c))) ≤
          (1 / 8) * ∑ j : Cell, Real.sqrt (norm2 (G j R)) * Real.sqrt EΨ := by
      have hoff := offers_nonneg v b G hg R
        (fun z y => Real.sqrt (Ψ (y - v.get R z c)))
        (fun _ _ => Real.sqrt_nonneg _)
        (fun z z' y hh => by rw [hh c hcb])
      refine hoff.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num))
      refine Finset.expect_le Finset.univ_nonempty fun z _ => ?_
      have hblur : (𝔼 u, flag (v.ok R z b) * Real.sqrt (Ψ (G j R u - v.get R z c))) ≤
          𝔼 y, density (G j R) y * Real.sqrt (Ψwid (y - v.get R z c)) := by
        rw [density, Smooth.change, ← Finset.univ_product_univ, Finset.expect_product]
        refine Finset.expect_le_expect fun u _ => ?_
        refine Finset.le_expect Finset.univ_nonempty fun d _ => ?_
        have hfl : flag (v.ok R z b) ≤ 1 := by unfold flag; split <;> norm_num
        have h1' : flag (v.ok R z b) * Real.sqrt (Ψ (G j R u - v.get R z c)) ≤
            Real.sqrt (Ψ (G j R u - v.get R z c)) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hfl (Real.sqrt_nonneg _)
        refine h1'.trans (Real.sqrt_le_sqrt ?_)
        have hsub : G j R u - v.get R z c + widen d = blur (G j R) (u, d) - v.get R z c := by
          unfold blur; abel
        rw [← hsub]
        exact hΨwid (G j R u - v.get R z c) d
      refine hblur.trans ?_
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (Smooth.norm_nonneg _), Real.sq_sqrt hE0]
      refine (Smooth.cauchy _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Smooth.norm_nonneg _)
      have hsq : (𝔼 y, (Real.sqrt (Ψwid (y - v.get R z c))) ^ 2) = 𝔼 y, Ψwid (y - v.get R z c) :=
        Finset.expect_congr rfl fun y _ => Real.sq_sqrt (hΨw0 _)
      rw [hsq]
      have htrans : (𝔼 y : Space, Ψwid (y - v.get R z c)) = 𝔼 y : Space, Ψwid y :=
        Fintype.expect_equiv (Equiv.subRight (v.get R z c)) _ _ fun _ => rfl
      rw [htrans]
      exact hE
    have hstep3 :
        (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u))) ≤
          Real.sqrt C * Real.sqrt EΨ *
            ((1 / 8) * ∑ j : Cell, 𝔼 R, Real.sqrt (norm2 (F i R)) * Real.sqrt (norm2 (G j R))) := by
      have hA : (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u))) ≤
          𝔼 R, Real.sqrt C * Real.sqrt (norm2 (F i R)) *
            ((1 / 8) * ∑ j : Cell, Real.sqrt (norm2 (G j R)) * Real.sqrt EΨ) := by
        refine Finset.expect_le_expect fun R _ => ?_
        refine (Finset.expect_le_expect fun z _ => hstep1 R z).trans ?_
        rw [← Finset.mul_expect]
        exact mul_le_mul_of_nonneg_left (hstep2 R) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      refine hA.trans_eq ?_
      have hRHS_eq :
          Real.sqrt C * Real.sqrt EΨ *
            ((1 / 8) * ∑ j : Cell, 𝔼 R, Real.sqrt (norm2 (F i R)) * Real.sqrt (norm2 (G j R))) =
          𝔼 R, ∑ j : Cell,
            Real.sqrt C * Real.sqrt EΨ * ((1 / 8) * (Real.sqrt (norm2 (F i R)) * Real.sqrt (norm2 (G j R)))) := by
        rw [Finset.expect_sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_expect, Finset.mul_expect]
      rw [hRHS_eq]
      refine Finset.expect_congr rfl fun R _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    refine hstep3.trans ?_
    have hcsR (j : Cell) :
        (𝔼 R, Real.sqrt (norm2 (F i R)) * Real.sqrt (norm2 (G j R))) ≤ 2 ^ 4 := by
      apply le_of_sq_le_sq _ (by positivity)
      refine (Smooth.cauchy _ _).trans ?_
      have hF : (𝔼 R, (Real.sqrt (norm2 (F i R))) ^ 2) = 𝔼 R, norm2 (F i R) :=
        Finset.expect_congr rfl fun R _ => Real.sq_sqrt (Smooth.norm_nonneg _)
      have hG : (𝔼 R, (Real.sqrt (norm2 (G j R))) ^ 2) = 𝔼 R, norm2 (G j R) :=
        Finset.expect_congr rfl fun R _ => Real.sq_sqrt (Smooth.norm_nonneg _)
      rw [hF, hG]
      refine (mul_le_mul (hqf i).light (hqg j).light
        (Finset.expect_nonneg fun _ _ => Smooth.norm_nonneg _) (by positivity)).trans ?_
      norm_num
    have hsum_j : (1 / 8) * ∑ j : Cell, 𝔼 R, Real.sqrt (norm2 (F i R)) * Real.sqrt (norm2 (G j R)) ≤
        2 ^ 12 := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hcsR j) (by norm_num)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; norm_num
    rw [Real.sqrt_mul hC0]
    refine (mul_le_mul_of_nonneg_left hsum_j (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcell_a i) (by norm_num)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

/-! ## Section 3: Exact digit-level `ZMod 2` Walsh identities -/

def pack2 (ξ : Bool → ZMod 2) : Fin 4 :=
  ⟨(ξ false).val + 2 * (ξ true).val, by
    have h0 : (ξ false).val < 2 := ZMod.val_lt (ξ false)
    have h1 : (ξ true).val < 2 := ZMod.val_lt (ξ true)
    omega⟩

def unpack2 (n : Fin 4) : Bool → ZMod 2 :=
  fun b => if b then ((n.val / 2) % 2 : ℕ) else (n.val % 2 : ℕ)

theorem pack2_unpack2 (n : Fin 4) : pack2 (unpack2 n) = n := by
  fin_cases n <;> decide

theorem unpack2_pack2 (ξ : Bool → ZMod 2) : unpack2 (pack2 ξ) = ξ := by
  funext b
  have h0 : ξ false = 0 ∨ ξ false = 1 := by
    have hv := ZMod.val_lt (ξ false)
    interval_cases h : (ξ false).val
    · left; exact (ZMod.val_eq_zero _).mp h
    · right; rw [← ZMod.natCast_zmod_val (ξ false), h]; rfl
  have h1 : ξ true = 0 ∨ ξ true = 1 := by
    have hv := ZMod.val_lt (ξ true)
    interval_cases h : (ξ true).val
    · left; exact (ZMod.val_eq_zero _).mp h
    · right; rw [← ZMod.natCast_zmod_val (ξ true), h]; rfl
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> cases b <;>
    simp [unpack2, pack2, h0, h1, ZMod.val_one]

def pack2Equiv : (Bool → ZMod 2) ≃ Fin 4 where
  toFun := pack2
  invFun := unpack2
  left_inv := unpack2_pack2
  right_inv := pack2_unpack2

private theorem chi_unpack2 (n m : Fin 4) :
    chi (unpack2 n) (unpack2 m) = (sign2 n.val m.val : ℝ) := by
  fin_cases n <;> fin_cases m <;>
    (simp [chi, dot, unpack2, sign2]; try exact fun h => absurd (by decide : (2 : ZMod 2) = 0) h)

private theorem pack2_digTag (d : Fin 4) : (pack2 (digTag d)).val = digTagNat d.val := by
  revert d; decide +kernel

private theorem pack2_add_aux (m1 m2 : Fin 4) :
    (pack2 (unpack2 m1 + unpack2 m2)).val = m1.val ^^^ m2.val := by
  revert m1 m2; decide +kernel

private theorem pack2_add (u v : Bool → ZMod 2) :
    (pack2 (u + v)).val = (pack2 u).val ^^^ (pack2 v).val := by
  conv_lhs => rw [← unpack2_pack2 u, ← unpack2_pack2 v]
  exact pack2_add_aux (pack2 u) (pack2 v)

theorem chi_digTag_eq_sign2 (ξ : Bool → ZMod 2) (d : Fin 4) :
    chi ξ (digTag d) = (sign2 (pack2 ξ).val (digTagNat d.val) : ℝ) := by
  conv_lhs => rw [← unpack2_pack2 ξ, ← unpack2_pack2 (digTag d)]
  rw [chi_unpack2, pack2_digTag]

theorem chi_xor_digTag (ξ : Bool → ZMod 2) (d1 d2 : Fin 4) :
    chi ξ (digTag d1 + digTag d2) =
      (sign2 (pack2 ξ).val (digTagNat d1.val ^^^ digTagNat d2.val) : ℝ) := by
  conv_lhs => rw [← unpack2_pack2 ξ, ← unpack2_pack2 (digTag d1 + digTag d2)]
  rw [chi_unpack2, pack2_add, pack2_digTag, pack2_digTag]

theorem chi_xor3_digTag (ξ : Bool → ZMod 2) (d1 d2 d3 : Fin 4) :
    chi ξ (digTag d1 + digTag d2 + digTag d3) =
      (sign2 (pack2 ξ).val (digTagNat d1.val ^^^ digTagNat d2.val ^^^ digTagNat d3.val) : ℝ) := by
  conv_lhs => rw [← unpack2_pack2 ξ, ← unpack2_pack2 (digTag d1 + digTag d2 + digTag d3)]
  rw [chi_unpack2, pack2_add, pack2_add, pack2_digTag, pack2_digTag, pack2_digTag]

private theorem hat1_int_eq (n : Fin 4) :
    (∑ u : Fin 4, sign2 n.val (digTagNat u.val)) = hat1Int n := by
  revert n; decide +kernel

theorem hat1_eq (ξ : Bool → ZMod 2) :
    (∑ u : Fin 4, chi ξ (digTag u)) = (hat1Int (pack2 ξ) : ℝ) := by
  simp_rw [chi_digTag_eq_sign2]
  exact_mod_cast hat1_int_eq (pack2 ξ)

private theorem T2_int_eq (dr n : Fin 4) (cin cout : Fin 2) :
    (∑ u : Fin 4, if (u.val + dr.val + cin.val) / 4 = cout.val then
      sign2 n.val (digTagNat u.val ^^^ digTagNat ((u.val + dr.val + cin.val) % 4)) else 0) =
    T2Int dr.val n.val cin.val cout.val := by
  revert dr n cin cout; decide +kernel

theorem T2_eq (dr : Fin 4) (ξ : Bool → ZMod 2) (cin cout : Fin 2) :
    (∑ u : Fin 4, flag ((u.val + dr.val + cin.val) / 4 = cout.val) *
      chi ξ (digTag u + digTag ⟨(u.val + dr.val + cin.val) % 4, Nat.mod_lt _ (by decide)⟩)) =
    (T2Int dr.val (pack2 ξ).val cin.val cout.val : ℝ) := by
  have h1 : ∀ u : Fin 4,
      flag ((u.val + dr.val + cin.val) / 4 = cout.val) *
        chi ξ (digTag u + digTag ⟨(u.val + dr.val + cin.val) % 4, Nat.mod_lt _ (by decide)⟩) =
      ((if (u.val + dr.val + cin.val) / 4 = cout.val then
        sign2 (pack2 ξ).val (digTagNat u.val ^^^ digTagNat ((u.val + dr.val + cin.val) % 4)) else 0 : ℤ) : ℝ) := by
    intro u
    rw [chi_xor_digTag]
    by_cases h : (u.val + dr.val + cin.val) / 4 = cout.val
    · simp only [flag, h, ↓reduceIte, one_mul]
    · simp only [flag, h, ↓reduceIte, zero_mul, Int.cast_zero]
  simp_rw [h1]
  exact_mod_cast T2_int_eq dr (pack2 ξ) cin cout

private theorem M3_int_eq (yr n s1 s2 : Fin 4) :
    (∑ u : Fin 4, if ((u.val + yr.val + s1.val / 2) / 4) * 2 + ((2 * u.val + s1.val % 2) / 4) = s2.val then
      sign2 n.val (digTagNat ((u.val + yr.val + s1.val / 2) % 4) ^^^ digTagNat ((2 * u.val + s1.val % 2) % 4)) else 0) =
    M3Int yr.val n.val s1.val s2.val := by
  revert yr n s1 s2; decide +kernel

theorem M3_eq (yr : Fin 4) (ξ : Bool → ZMod 2) (s1 s2 : Fin 4) :
    (∑ u : Fin 4, flag (((u.val + yr.val + s1.val / 2) / 4) * 2 + ((2 * u.val + s1.val % 2) / 4) = s2.val) *
      chi ξ (digTag ⟨(u.val + yr.val + s1.val / 2) % 4, Nat.mod_lt _ (by decide)⟩ +
             digTag ⟨(2 * u.val + s1.val % 2) % 4, Nat.mod_lt _ (by decide)⟩)) =
    (M3Int yr.val (pack2 ξ).val s1.val s2.val : ℝ) := by
  have h1 : ∀ u : Fin 4,
      flag (((u.val + yr.val + s1.val / 2) / 4) * 2 + ((2 * u.val + s1.val % 2) / 4) = s2.val) *
        chi ξ (digTag ⟨(u.val + yr.val + s1.val / 2) % 4, Nat.mod_lt _ (by decide)⟩ +
               digTag ⟨(2 * u.val + s1.val % 2) % 4, Nat.mod_lt _ (by decide)⟩) =
      ((if ((u.val + yr.val + s1.val / 2) / 4) * 2 + ((2 * u.val + s1.val % 2) / 4) = s2.val then
        sign2 (pack2 ξ).val (digTagNat ((u.val + yr.val + s1.val / 2) % 4) ^^^ digTagNat ((2 * u.val + s1.val % 2) % 4)) else 0 : ℤ) : ℝ) := by
    intro u
    rw [chi_xor_digTag]
    by_cases h : ((u.val + yr.val + s1.val / 2) / 4) * 2 + ((2 * u.val + s1.val % 2) / 4) = s2.val
    · simp only [flag, h, ↓reduceIte, one_mul]
    · simp only [flag, h, ↓reduceIte, zero_mul, Int.cast_zero]
  simp_rw [h1]
  exact_mod_cast M3_int_eq yr (pack2 ξ) s1 s2

private theorem Mr3_int_eq (d1 d2 n s1 s2 : Fin 4) :
    (∑ u : Fin 4, if ((u.val + d1.val + s1.val / 2) / 4) * 2 + ((u.val + d2.val + s1.val % 2) / 4) = s2.val then
      sign2 n.val (digTagNat u.val ^^^
        digTagNat ((u.val + d1.val + s1.val / 2) % 4) ^^^
        digTagNat ((u.val + d2.val + s1.val % 2) % 4)) else 0) =
    Mr3Int d1.val d2.val n.val s1.val s2.val := by
  revert d1 d2 n s1 s2; decide +kernel

theorem Mr3_eq (d1 d2 : Fin 4) (ξ : Bool → ZMod 2) (s1 s2 : Fin 4) :
    (∑ u : Fin 4, flag (((u.val + d1.val + s1.val / 2) / 4) * 2 + ((u.val + d2.val + s1.val % 2) / 4) = s2.val) *
      chi ξ (digTag u +
             digTag ⟨(u.val + d1.val + s1.val / 2) % 4, Nat.mod_lt _ (by decide)⟩ +
             digTag ⟨(u.val + d2.val + s1.val % 2) % 4, Nat.mod_lt _ (by decide)⟩)) =
    (Mr3Int d1.val d2.val (pack2 ξ).val s1.val s2.val : ℝ) := by
  have h1 : ∀ u : Fin 4,
      flag (((u.val + d1.val + s1.val / 2) / 4) * 2 + ((u.val + d2.val + s1.val % 2) / 4) = s2.val) *
        chi ξ (digTag u +
               digTag ⟨(u.val + d1.val + s1.val / 2) % 4, Nat.mod_lt _ (by decide)⟩ +
               digTag ⟨(u.val + d2.val + s1.val % 2) % 4, Nat.mod_lt _ (by decide)⟩) =
      ((if ((u.val + d1.val + s1.val / 2) / 4) * 2 + ((u.val + d2.val + s1.val % 2) / 4) = s2.val then
        sign2 (pack2 ξ).val (digTagNat u.val ^^^
          digTagNat ((u.val + d1.val + s1.val / 2) % 4) ^^^
          digTagNat ((u.val + d2.val + s1.val % 2) % 4)) else 0 : ℤ) : ℝ) := by
    intro u
    rw [chi_xor3_digTag]
    by_cases h : ((u.val + d1.val + s1.val / 2) / 4) * 2 + ((u.val + d2.val + s1.val % 2) / 4) = s2.val
    · simp only [flag, h, ↓reduceIte, one_mul]
    · simp only [flag, h, ↓reduceIte, zero_mul, Int.cast_zero]
  simp_rw [h1]
  exact_mod_cast Mr3_int_eq d1 d2 (pack2 ξ) s1 s2

/-! ## Section 4: Exact `3×3` `Sym^4` 7-digit word identity -/

/-- One-digit `T2` matrix multiplication on a `2`-vector `(x0, x1)` (scaled by `4`). -/
def t2Apply (dr : ℕ) (xir : Fin 4) (v : ℝ × ℝ) : ℝ × ℝ :=
  let m := t2Mat dr xir.val
  (((m.1 : ℝ) * v.1 + (m.2.1 : ℝ) * v.2) / 4,
   ((m.2.2.1 : ℝ) * v.1 + (m.2.2.2 : ℝ) * v.2) / 4)

/-- Base `Sym^4` identity for `r = 6` (`v = (1, 1)`). -/
theorem sym4_init_eq (d : Fin 4) (a0 a1 : ℝ) :
    (∑ x : Fin 4, (a0 * (t2Apply d.val x (1, 1)).1 + a1 * (t2Apply d.val x (1, 1)).2) ^ 4) =
      (a0 ^ 4 * ((s4Init d.val).1 : ℝ) +
       6 * a0 ^ 2 * a1 ^ 2 * ((s4Init d.val).2.1 : ℝ) +
       a1 ^ 4 * ((s4Init d.val).2.2 : ℝ)) / 64 := by
  fin_cases d <;> simp [Fin.sum_univ_four, t2Apply, t2Mat, s4Init] <;> ring

/-- Inductive `Sym^4` step identity for `d ∈ Fin 4`. -/
theorem sym4_step_eq (d : Fin 4) (a0 a1 v0 v2 v4 : ℝ) :
    (∑ x : Fin 4,
      let m := t2Mat d.val x.val
      let b0 := (a0 * (m.1 : ℝ) + a1 * (m.2.2.1 : ℝ)) / 4
      let b1 := (a0 * (m.2.1 : ℝ) + a1 * (m.2.2.2 : ℝ)) / 4
      b0 ^ 4 * v0 + 6 * b0 ^ 2 * b1 ^ 2 * v2 + b1 ^ 4 * v4) =
    (a0 ^ 4 * (match d.val with | 0 => 256 * v0 | 1 => 41 * v0 + 30 * v2 + v4 | 2 => 8 * v0 + 48 * v2 + 8 * v4 | _ => v0 + 30 * v2 + 41 * v4) +
     6 * a0 ^ 2 * a1 ^ 2 * (match d.val with | 0 => 80 * v0 + 16 * v2 | 1 => 18 * v0 + 44 * v2 + 2 * v4 | 2 => 2 * v0 + 44 * v2 + 18 * v4 | _ => 16 * v2 + 80 * v4) +
     a1 ^ 4 * (match d.val with | 0 => 41 * v0 + 30 * v2 + v4 | 1 => 8 * v0 + 48 * v2 + 8 * v4 | 2 => v0 + 30 * v2 + 41 * v4 | _ => 256 * v4)) / 64 := by
  fin_cases d <;> simp [Fin.sum_univ_four, t2Mat] <;> ring

/-- Multi-digit `T2` transfer vector on `Fin k` digits: `(M0(q, ξ), M1(q, ξ))`. -/
def wordT2Vec : (k : ℕ) → ℕ → (Fin k → Fin 4) → ℝ × ℝ
  | 0, _, _ => (1, 1)
  | k + 1, q, ξ =>
    t2Apply (q % 4) (ξ 0) (wordT2Vec k (q / 4) (fun r => ξ r.succ))

/-- Exact `Sym^4` 7-digit sum over all `16,384` Fourier modes `ξ : Fin 7 → Fin 4`. -/
theorem sym4_word_eq (q : ℕ) (a0 a1 : ℝ) :
    (∑ ξ : Fin 7 → Fin 4,
      (a0 * (wordT2Vec 7 q ξ).1 + a1 * (wordT2Vec 7 q ξ).2) ^ 4) =
    (a0 ^ 4 * ((s4VecOf q).1 : ℝ) +
     6 * a0 ^ 2 * a1 ^ 2 * ((s4VecOf q).2.1 : ℝ) +
     a1 ^ 4 * ((s4VecOf q).2.2 : ℝ)) / (64 : ℝ) ^ 7 := by
  have hstep_gen : ∀ (k : ℕ) (q' : ℕ) (v : ℕ × ℕ × ℕ) (D : ℝ), 0 < D →
      (∀ b0 b1 : ℝ, (∑ ξ : Fin k → Fin 4, (b0 * (wordT2Vec k q' ξ).1 + b1 * (wordT2Vec k q' ξ).2) ^ 4) =
        (b0 ^ 4 * (v.1 : ℝ) + 6 * b0 ^ 2 * b1 ^ 2 * (v.2.1 : ℝ) + b1 ^ 4 * (v.2.2 : ℝ)) / D) →
      ∀ (d : ℕ) (c0 c1 : ℝ),
        (∑ ξ : Fin (k + 1) → Fin 4,
          (c0 * (wordT2Vec (k + 1) (d % 4 + 4 * q') ξ).1 +
           c1 * (wordT2Vec (k + 1) (d % 4 + 4 * q') ξ).2) ^ 4) =
        (c0 ^ 4 * ((s4Step (d % 4) v).1 : ℝ) +
         6 * c0 ^ 2 * c1 ^ 2 * ((s4Step (d % 4) v).2.1 : ℝ) +
         c1 ^ 4 * ((s4Step (d % 4) v).2.2 : ℝ)) / (D * 64) := by
    intro k q' v D _ ih d c0 c1
    have hsplit : (∑ ξ : Fin (k + 1) → Fin 4,
        (c0 * (wordT2Vec (k + 1) (d % 4 + 4 * q') ξ).1 +
         c1 * (wordT2Vec (k + 1) (d % 4 + 4 * q') ξ).2) ^ 4) =
      ∑ x : Fin 4, ∑ ξ' : Fin k → Fin 4,
        (((c0 * (t2Mat (d % 4) x.val).1 + c1 * (t2Mat (d % 4) x.val).2.2.1) / 4) * (wordT2Vec k q' ξ').1 +
         ((c0 * (t2Mat (d % 4) x.val).2.1 + c1 * (t2Mat (d % 4) x.val).2.2.2) / 4) * (wordT2Vec k q' ξ').2) ^ 4 := by
      let e : (Fin (k + 1) → Fin 4) ≃ (Fin 4 × (Fin k → Fin 4)) :=
        { toFun := fun ξ => (ξ 0, fun r => ξ r.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun ξ => by funext i; refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨_, _⟩ => rfl }
      have heq := Fintype.sum_equiv e
        (fun ξ => (c0 * (wordT2Vec (k + 1) (d % 4 + 4 * q') ξ).1 +
          c1 * (wordT2Vec (k + 1) (d % 4 + 4 * q') ξ).2) ^ 4)
        (fun p : Fin 4 × (Fin k → Fin 4) =>
          (((c0 * (t2Mat (d % 4) p.1.val).1 + c1 * (t2Mat (d % 4) p.1.val).2.2.1) / 4) * (wordT2Vec k q' p.2).1 +
           ((c0 * (t2Mat (d % 4) p.1.val).2.1 + c1 * (t2Mat (d % 4) p.1.val).2.2.2) / 4) * (wordT2Vec k q' p.2).2) ^ 4)
        (fun ξ => by
          simp only [e, Equiv.coe_fn_mk, wordT2Vec, t2Apply,
            show (d % 4 + 4 * q') % 4 = d % 4 by omega,
            show (d % 4 + 4 * q') / 4 = q' by omega]
          congr 1; ring)
      rw [heq, Fintype.sum_prod_type]
    rw [hsplit]
    simp_rw [ih]
    rw [← Finset.sum_div]
    have hs := sym4_step_eq ⟨d % 4, Nat.mod_lt _ (by decide)⟩ c0 c1 (v.1 : ℝ) (v.2.1 : ℝ) (v.2.2 : ℝ)
    dsimp only at hs
    rw [hs, div_div, mul_comm 64 D]
    congr 1
    set dm := d % 4
    have hdm : dm < 4 := Nat.mod_lt _ (by decide)
    interval_cases dm <;> dsimp only [s4Step] <;> push_cast <;> ring
  have hbase : ∀ (q6 : ℕ) (b0 b1 : ℝ),
      (∑ ξ : Fin 1 → Fin 4, (b0 * (wordT2Vec 1 q6 ξ).1 + b1 * (wordT2Vec 1 q6 ξ).2) ^ 4) =
        (b0 ^ 4 * ((s4Init (q6 % 4)).1 : ℝ) +
         6 * b0 ^ 2 * b1 ^ 2 * ((s4Init (q6 % 4)).2.1 : ℝ) +
         b1 ^ 4 * ((s4Init (q6 % 4)).2.2 : ℝ)) / 64 := by
    intro q6 b0 b1
    let e1 : (Fin 1 → Fin 4) ≃ Fin 4 := Equiv.funUnique (Fin 1) (Fin 4)
    have hrew : (∑ ξ : Fin 1 → Fin 4, (b0 * (wordT2Vec 1 q6 ξ).1 + b1 * (wordT2Vec 1 q6 ξ).2) ^ 4) =
        ∑ x : Fin 4, (b0 * (t2Apply (q6 % 4) x (1, 1)).1 + b1 * (t2Apply (q6 % 4) x (1, 1)).2) ^ 4 :=
      Fintype.sum_equiv e1 _ _ fun ξ => rfl
    rw [hrew]
    simpa only using sym4_init_eq ⟨q6 % 4, Nat.mod_lt _ (by decide)⟩ b0 b1
  have h1 := fun b0 b1 => hstep_gen 1 (q / 4096) (s4Init ((q / 4096) % 4)) 64 (by norm_num) (hbase (q / 4096)) (q / 1024) b0 b1
  have h2 := fun b0 b1 => hstep_gen 2 (q / 1024) (s4Step ((q / 1024) % 4) (s4Init ((q / 4096) % 4))) (64 * 64) (by norm_num)
    (fun c0 c1 => by simpa [show (q / 1024) % 4 + 4 * (q / 4096) = q / 1024 by omega] using h1 c0 c1) (q / 256) b0 b1
  have h3 := fun b0 b1 => hstep_gen 3 (q / 256) _ (64 * 64 * 64) (by norm_num)
    (fun c0 c1 => by simpa [show (q / 256) % 4 + 4 * (q / 1024) = q / 256 by omega] using h2 c0 c1) (q / 64) b0 b1
  have h4 := fun b0 b1 => hstep_gen 4 (q / 64) _ (64 * 64 * 64 * 64) (by norm_num)
    (fun c0 c1 => by simpa [show (q / 64) % 4 + 4 * (q / 256) = q / 64 by omega] using h3 c0 c1) (q / 16) b0 b1
  have h5 := fun b0 b1 => hstep_gen 5 (q / 16) _ (64 * 64 * 64 * 64 * 64) (by norm_num)
    (fun c0 c1 => by simpa [show (q / 16) % 4 + 4 * (q / 64) = q / 16 by omega] using h4 c0 c1) (q / 4) b0 b1
  have h6 := hstep_gen 6 (q / 4) _ (64 * 64 * 64 * 64 * 64 * 64) (by norm_num)
    (fun c0 c1 => by simpa [show (q / 4) % 4 + 4 * (q / 16) = q / 4 by omega] using h5 c0 c1) q a0 a1
  simpa [s4VecOf, show q % 4 + 4 * (q / 4) = q by omega, show (64 : ℝ) ^ 7 = 64 * 64 * 64 * 64 * 64 * 64 * 64 by norm_num] using h6

/-! ## Section 5: General 4-state `2+2+2+1` subspace chain Legendre-Fenchel bound -/

/-- One-coordinate coset peel for a weighted chain product: peels coordinate `a` from `W`
into range `R` and kernel `K`, bounding the outer `R`-average by `B^(dim R) * lfFactor B`. -/
theorem coset_peel_weighted {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (W : Submodule (ZMod 2) (∀ i : α, β i → ZMod 2))
    (a : α) (u : ∀ i : α, β i → ZMod 2)
    (g : (β a → ZMod 2) → ℝ) (hg : ∀ x, 0 ≤ g x)
    (rest : (∀ i : α, β i → ZMod 2) → ℝ)
    {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C)
    (hker : ∀ (K : Submodule (ZMod 2) (∀ i : α, β i → ZMod 2)) (w : ∀ i : α, β i → ZMod 2),
      K ≤ W → (∀ ξ ∈ K, ξ a = 0) →
      (1 / (2 ^ Module.finrank (ZMod 2) K : ℝ)) * ∑ κ ∈ subFinset K, rest (w + κ) ≤
        B ^ Module.finrank (ZMod 2) K * C) :
    (1 / (2 ^ Module.finrank (ZMod 2) W : ℝ)) *
      ∑ ξ ∈ subFinset W, g (u a + ξ a) * rest (u + ξ) ≤
      B ^ Module.finrank (ZMod 2) W * (lfFactor B g * C) := by
  open scoped Classical in
  let π : W →ₗ[ZMod 2] (β a → ZMod 2) :=
    { toFun := fun ξ => ξ.val a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let R := LinearMap.range π
  let K : Submodule (ZMod 2) (∀ i : α, β i → ZMod 2) := (LinearMap.ker π).map W.subtype
  have hK_mem : ∀ ξ, ξ ∈ K ↔ ξ ∈ W ∧ ξ a = 0 := by
    intro ξ
    simp only [K, Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, π,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨w, hw, heq⟩ => heq ▸ ⟨w.property, hw⟩, fun ⟨hW, ha0⟩ => ⟨⟨ξ, hW⟩, ha0, rfl⟩⟩
  have hdimK : Module.finrank (ZMod 2) (LinearMap.ker π) = Module.finrank (ZMod 2) K :=
    (Submodule.equivMapOfInjective W.subtype Subtype.val_injective (LinearMap.ker π)).finrank_eq
  have hdimW : Module.finrank (ZMod 2) R + Module.finrank (ZMod 2) K =
      Module.finrank (ZMod 2) W := by
    rw [← hdimK]; exact LinearMap.finrank_range_add_finrank_ker π
  have hsec : ∀ r : β a → ZMod 2, r ∈ R → ∃ w ∈ W, w a = r := fun r ⟨w, hw⟩ => ⟨w.val, w.property, hw⟩
  let σ : (β a → ZMod 2) → (∀ i : α, β i → ZMod 2) :=
    fun r => if hr : r ∈ R then (hsec r hr).choose else 0
  have hσW : ∀ r ∈ R, σ r ∈ W := fun r hr => by
    simp only [σ, hr, ↓reduceDIte]; exact (hsec r hr).choose_spec.1
  have hσa : ∀ r ∈ R, σ r a = r := fun r hr => by
    simp only [σ, hr, ↓reduceDIte]; exact (hsec r hr).choose_spec.2
  have hsum :
      (∑ ξ ∈ subFinset W, g (u a + ξ a) * rest (u + ξ)) =
      ∑ r ∈ subFinset R, g (u a + r) * ∑ κ ∈ subFinset K, rest ((u + σ r) + κ) := by
    have hbij :
        (∑ ξ ∈ subFinset W, g (u a + ξ a) * rest (u + ξ)) =
        ∑ p ∈ (subFinset R ×ˢ subFinset K), g (u a + (σ p.1 + p.2) a) * rest (u + (σ p.1 + p.2)) := by
      refine (Finset.sum_bij (fun p _ => σ p.1 + p.2) ?_ ?_ ?_ ?_).symm
      · intro ⟨r, κ⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hr, hκ⟩
        exact mem_subFinset.mpr (W.add_mem (hσW r (mem_subFinset.mp hr)) ((hK_mem κ).mp (mem_subFinset.mp hκ)).1)
      · intro ⟨r₁, κ₁⟩ hp₁ ⟨r₂, κ₂⟩ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨hr₁, hκ₁⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hr₂, hκ₂⟩
        have hr : r₁ = r₂ := by
          have ha1 := congrFun heq a
          simp only [Pi.add_apply, hσa r₁ (mem_subFinset.mp hr₁), hσa r₂ (mem_subFinset.mp hr₂),
            ((hK_mem κ₁).mp (mem_subFinset.mp hκ₁)).2, ((hK_mem κ₂).mp (mem_subFinset.mp hκ₂)).2,
            add_zero] at ha1
          exact ha1
        subst hr; exact Prod.ext rfl (add_left_cancel heq)
      · intro ξ hξ
        have hξW := mem_subFinset.mp hξ
        have hrR : ξ a ∈ R := ⟨⟨ξ, hξW⟩, rfl⟩
        have hκK : ξ - σ (ξ a) ∈ K := (hK_mem _).mpr ⟨W.sub_mem hξW (hσW _ hrR), by
          simp only [Pi.sub_apply, hσa _ hrR, sub_self]⟩
        exact ⟨(ξ a, ξ - σ (ξ a)), Finset.mem_product.mpr ⟨mem_subFinset.mpr hrR, mem_subFinset.mpr hκK⟩,
          add_sub_cancel _ _⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    have ha_eq : (σ r + κ) a = r := by
      simp only [Pi.add_apply, hσa r (mem_subFinset.mp hr), ((hK_mem κ).mp (mem_subFinset.mp hκ)).2, add_zero]
    rw [ha_eq, add_assoc]
  have hpowW : (2 ^ Module.finrank (ZMod 2) W : ℝ) =
      (2 ^ Module.finrank (ZMod 2) R : ℝ) * (2 ^ Module.finrank (ZMod 2) K : ℝ) := by
    rw [← hdimW, pow_add]
  have hLHS :
      (1 / (2 ^ Module.finrank (ZMod 2) W : ℝ)) * ∑ ξ ∈ subFinset W, g (u a + ξ a) * rest (u + ξ) =
      (1 / (2 ^ Module.finrank (ZMod 2) R : ℝ)) *
        ∑ r ∈ subFinset R, g (u a + r) *
          ((1 / (2 ^ Module.finrank (ZMod 2) K : ℝ)) * ∑ κ ∈ subFinset K, rest ((u + σ r) + κ)) := by
    rw [hsum, hpowW, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hLHS]
  have hstep1 :
      (1 / (2 ^ Module.finrank (ZMod 2) R : ℝ)) *
        ∑ r ∈ subFinset R, g (u a + r) *
          ((1 / (2 ^ Module.finrank (ZMod 2) K : ℝ)) * ∑ κ ∈ subFinset K, rest ((u + σ r) + κ)) ≤
      ((1 / (2 ^ Module.finrank (ZMod 2) R : ℝ)) * ∑ r ∈ subFinset R, g (u a + r)) *
        (B ^ Module.finrank (ZMod 2) K * C) := by
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun r _ => ?_
    exact mul_le_mul_of_nonneg_left (hker K (u + σ r) (fun ξ hξ => ((hK_mem ξ).mp hξ).1)
      (fun ξ hξ => ((hK_mem ξ).mp hξ).2)) (hg _)
  let kR := Module.finrank (ZMod 2) R
  have hkR_le : kR ≤ Fintype.card (β a) := by
    have h1 : Module.finrank (ZMod 2) R ≤ Module.finrank (ZMod 2) (β a → ZMod 2) := Submodule.finrank_le R
    rwa [Module.finrank_pi] at h1
  let SR : Finset (β a → ZMod 2) := (subFinset R).image (fun r => u a + r)
  have hSR_card : SR.card = 2 ^ kR := by
    rw [Finset.card_image_of_injective _ (fun _ _ hEq => add_left_cancel hEq), card_subFinset]
  have houter : (1 / (2 ^ kR : ℝ)) * ∑ r ∈ subFinset R, g (u a + r) ≤ B ^ kR * lfFactor B g := by
    have hsumSR : ∑ r ∈ subFinset R, g (u a + r) = ∑ x ∈ SR, g x :=
      (Finset.sum_image (f := g) (fun _ _ _ _ hxy => add_left_cancel hxy)).symm
    rw [hsumSR, one_div_mul_eq_div]
    have h1 := sum_le_topAvg g SR hSR_card
    have h2 := topAvg_div_le_lfFactor (B := B) g hkR_le
    have h3 : topAvg g kR ≤ B ^ kR * lfFactor B g := by rwa [div_le_iff₀ (by positivity), mul_comm] at h2
    exact h1.trans h3
  refine hstep1.trans ?_
  refine (mul_le_mul_of_nonneg_right houter (mul_nonneg (by positivity) hC)).trans ?_
  rw [← hdimW, pow_add]; exact le_of_eq (by ring)

/-- One-coordinate matrix-row coset peel: peels coordinate `a` from `W` for a finite state sum
`∑ s', w (u a + ξ a) s' * rest s' (u + ξ)`, keeping `∑ s', w x s'` inside `lfFactor B`. -/
theorem coset_peel_rowsum {α σ : Type*} [Fintype α] [DecidableEq α] [Fintype σ] {β : α → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (W : Submodule (ZMod 2) (∀ i : α, β i → ZMod 2))
    (a : α) (u : ∀ i : α, β i → ZMod 2)
    (wt : (β a → ZMod 2) → σ → ℝ) (hwt : ∀ x s, 0 ≤ wt x s)
    (rest : σ → (∀ i : α, β i → ZMod 2) → ℝ)
    {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C)
    (hker : ∀ (K : Submodule (ZMod 2) (∀ i : α, β i → ZMod 2)) (w : ∀ i : α, β i → ZMod 2) (s : σ),
      K ≤ W → (∀ ξ ∈ K, ξ a = 0) →
      (1 / (2 ^ Module.finrank (ZMod 2) K : ℝ)) * ∑ κ ∈ subFinset K, rest s (w + κ) ≤
        B ^ Module.finrank (ZMod 2) K * C) :
    (1 / (2 ^ Module.finrank (ZMod 2) W : ℝ)) *
      ∑ ξ ∈ subFinset W, (∑ s : σ, wt (u a + ξ a) s * rest s (u + ξ)) ≤
      B ^ Module.finrank (ZMod 2) W * (lfFactor B (fun x => ∑ s : σ, wt x s) * C) := by
  open scoped Classical in
  let π : W →ₗ[ZMod 2] (β a → ZMod 2) :=
    { toFun := fun ξ => ξ.val a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let R := LinearMap.range π
  let K : Submodule (ZMod 2) (∀ i : α, β i → ZMod 2) := (LinearMap.ker π).map W.subtype
  have hK_mem : ∀ ξ, ξ ∈ K ↔ ξ ∈ W ∧ ξ a = 0 := by
    intro ξ
    simp only [K, Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, π,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨w, hw, heq⟩ => heq ▸ ⟨w.property, hw⟩, fun ⟨hW, ha0⟩ => ⟨⟨ξ, hW⟩, ha0, rfl⟩⟩
  have hdimK : Module.finrank (ZMod 2) (LinearMap.ker π) = Module.finrank (ZMod 2) K :=
    (Submodule.equivMapOfInjective W.subtype Subtype.val_injective (LinearMap.ker π)).finrank_eq
  have hdimW : Module.finrank (ZMod 2) R + Module.finrank (ZMod 2) K =
      Module.finrank (ZMod 2) W := by
    rw [← hdimK]; exact LinearMap.finrank_range_add_finrank_ker π
  have hsec : ∀ r : β a → ZMod 2, r ∈ R → ∃ w ∈ W, w a = r := fun r ⟨w, hw⟩ => ⟨w.val, w.property, hw⟩
  let σs : (β a → ZMod 2) → (∀ i : α, β i → ZMod 2) :=
    fun r => if hr : r ∈ R then (hsec r hr).choose else 0
  have hσW : ∀ r ∈ R, σs r ∈ W := fun r hr => by
    simp only [σs, hr, ↓reduceDIte]; exact (hsec r hr).choose_spec.1
  have hσa : ∀ r ∈ R, σs r a = r := fun r hr => by
    simp only [σs, hr, ↓reduceDIte]; exact (hsec r hr).choose_spec.2
  have hsum :
      (∑ ξ ∈ subFinset W, ∑ s : σ, wt (u a + ξ a) s * rest s (u + ξ)) =
      ∑ r ∈ subFinset R, ∑ s : σ, wt (u a + r) s * ∑ κ ∈ subFinset K, rest s ((u + σs r) + κ) := by
    have hbij :
        (∑ ξ ∈ subFinset W, ∑ s : σ, wt (u a + ξ a) s * rest s (u + ξ)) =
        ∑ p ∈ (subFinset R ×ˢ subFinset K),
          ∑ s : σ, wt (u a + (σs p.1 + p.2) a) s * rest s (u + (σs p.1 + p.2)) := by
      refine (Finset.sum_bij (fun p _ => σs p.1 + p.2) ?_ ?_ ?_ ?_).symm
      · intro ⟨r, κ⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hr, hκ⟩
        exact mem_subFinset.mpr (W.add_mem (hσW r (mem_subFinset.mp hr)) ((hK_mem κ).mp (mem_subFinset.mp hκ)).1)
      · intro ⟨r₁, κ₁⟩ hp₁ ⟨r₂, κ₂⟩ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨hr₁, hκ₁⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hr₂, hκ₂⟩
        have hr : r₁ = r₂ := by
          have ha1 := congrFun heq a
          simp only [Pi.add_apply, hσa r₁ (mem_subFinset.mp hr₁), hσa r₂ (mem_subFinset.mp hr₂),
            ((hK_mem κ₁).mp (mem_subFinset.mp hκ₁)).2, ((hK_mem κ₂).mp (mem_subFinset.mp hκ₂)).2,
            add_zero] at ha1
          exact ha1
        subst hr; exact Prod.ext rfl (add_left_cancel heq)
      · intro ξ hξ
        have hξW := mem_subFinset.mp hξ
        have hrR : ξ a ∈ R := ⟨⟨ξ, hξW⟩, rfl⟩
        have hκK : ξ - σs (ξ a) ∈ K := (hK_mem _).mpr ⟨W.sub_mem hξW (hσW _ hrR), by
          simp only [Pi.sub_apply, hσa _ hrR, sub_self]⟩
        exact ⟨(ξ a, ξ - σs (ξ a)), Finset.mem_product.mpr ⟨mem_subFinset.mpr hrR, mem_subFinset.mpr hκK⟩,
          add_sub_cancel _ _⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    have ha_eq : (σs r + κ) a = r := by
      simp only [Pi.add_apply, hσa r (mem_subFinset.mp hr), ((hK_mem κ).mp (mem_subFinset.mp hκ)).2, add_zero]
    rw [ha_eq, add_assoc]
  have hpowW : (2 ^ Module.finrank (ZMod 2) W : ℝ) =
      (2 ^ Module.finrank (ZMod 2) R : ℝ) * (2 ^ Module.finrank (ZMod 2) K : ℝ) := by
    rw [← hdimW, pow_add]
  have hLHS :
      (1 / (2 ^ Module.finrank (ZMod 2) W : ℝ)) *
        ∑ ξ ∈ subFinset W, ∑ s : σ, wt (u a + ξ a) s * rest s (u + ξ) =
      (1 / (2 ^ Module.finrank (ZMod 2) R : ℝ)) *
        ∑ r ∈ subFinset R, ∑ s : σ, wt (u a + r) s *
          ((1 / (2 ^ Module.finrank (ZMod 2) K : ℝ)) * ∑ κ ∈ subFinset K, rest s ((u + σs r) + κ)) := by
    rw [hsum, hpowW, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hLHS]
  have hstep1 :
      (1 / (2 ^ Module.finrank (ZMod 2) R : ℝ)) *
        ∑ r ∈ subFinset R, ∑ s : σ, wt (u a + r) s *
          ((1 / (2 ^ Module.finrank (ZMod 2) K : ℝ)) * ∑ κ ∈ subFinset K, rest s ((u + σs r) + κ)) ≤
      ((1 / (2 ^ Module.finrank (ZMod 2) R : ℝ)) * ∑ r ∈ subFinset R, ∑ s : σ, wt (u a + r) s) *
        (B ^ Module.finrank (ZMod 2) K * C) := by
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    exact mul_le_mul_of_nonneg_left (hker K (u + σs r) s (fun ξ hξ => ((hK_mem ξ).mp hξ).1)
      (fun ξ hξ => ((hK_mem ξ).mp hξ).2)) (hwt _ _)
  let g : (β a → ZMod 2) → ℝ := fun x => ∑ s : σ, wt x s
  let kR := Module.finrank (ZMod 2) R
  have hkR_le : kR ≤ Fintype.card (β a) := by
    have h1 : Module.finrank (ZMod 2) R ≤ Module.finrank (ZMod 2) (β a → ZMod 2) := Submodule.finrank_le R
    rwa [Module.finrank_pi] at h1
  let SR : Finset (β a → ZMod 2) := (subFinset R).image (fun r => u a + r)
  have hSR_card : SR.card = 2 ^ kR := by
    rw [Finset.card_image_of_injective _ (fun _ _ hEq => add_left_cancel hEq), card_subFinset]
  have houter : (1 / (2 ^ kR : ℝ)) * ∑ r ∈ subFinset R, g (u a + r) ≤ B ^ kR * lfFactor B g := by
    have hsumSR : ∑ r ∈ subFinset R, g (u a + r) = ∑ x ∈ SR, g x :=
      (Finset.sum_image (f := g) (fun _ _ _ _ hxy => add_left_cancel hxy)).symm
    rw [hsumSR, one_div_mul_eq_div]
    have h1 := sum_le_topAvg g SR hSR_card
    have h2 := topAvg_div_le_lfFactor (B := B) g hkR_le
    have h3 : topAvg g kR ≤ B ^ kR * lfFactor B g := by rwa [div_le_iff₀ (by positivity), mul_comm] at h2
    exact h1.trans h3
  refine hstep1.trans ?_
  refine (mul_le_mul_of_nonneg_right houter (mul_nonneg (by positivity) hC)).trans ?_
  rw [← hdimW, pow_add]; exact le_of_eq (by ring)

/-- Sub-block bit index for a `2+2+2+1` split of `Fin 7 × Bool`. -/
def blk2221Type (j : Fin 4) : Type :=
  if j.val = 3 then Fin 1 × Bool else Fin 2 × Bool

instance (j : Fin 4) : Fintype (blk2221Type j) := by
  unfold blk2221Type; split_ifs <;> infer_instance

instance (j : Fin 4) : DecidableEq (blk2221Type j) := by
  unfold blk2221Type; split_ifs <;> infer_instance

/-- **4-state `2+2+2+1` chain subspace Legendre-Fenchel bound** (for Case 3 and `r = 3`):
peels each word `i ∈ Suffix` in 4 sub-blocks `(0, 1, 2, 3)` keeping `∑_{s'} |M_r(x)_{s, s'}|`
inside `lfFactor B`, allowing a finite mixture over `α : ι` of per-word transitions. -/
theorem chain2221_subspace_lf_bound {ι : Type*} [Fintype ι]
    (W : Submodule (ZMod 2) (∀ p : Suffix × Fin 4, blk2221Type p.2 → ZMod 2))
    (v0 : Suffix → ι → Fin 4 → ℝ) (hv0 : ∀ i α s, 0 ≤ v0 i α s)
    (M0 : Suffix → ι → (blk2221Type 0 → ZMod 2) → Fin 4 → Fin 4 → ℝ)
    (M1 : Suffix → ι → (blk2221Type 1 → ZMod 2) → Fin 4 → Fin 4 → ℝ)
    (M2 : Suffix → ι → (blk2221Type 2 → ZMod 2) → Fin 4 → Fin 4 → ℝ)
    (M3 : Suffix → ι → (blk2221Type 3 → ZMod 2) → Fin 4 → ℝ)
    {B Cstep Cend mass : ℝ} (hB : 0 < B) (hCs : 0 ≤ Cstep) (hCe : 0 ≤ Cend) (hM : 0 ≤ mass)
    (hv_mass : ∀ i, ∑ α : ι, ∑ s : Fin 4, v0 i α s ≤ mass)
    (h0 : ∀ i α s, lfFactor B (fun x => ∑ s' : Fin 4, |M0 i α x s s'|) ≤ Cstep)
    (h1 : ∀ i α s, lfFactor B (fun x => ∑ s' : Fin 4, |M1 i α x s s'|) ≤ Cstep)
    (h2 : ∀ i α s, lfFactor B (fun x => ∑ s' : Fin 4, |M2 i α x s s'|) ≤ Cstep)
    (h3 : ∀ i α s, lfFactor B (fun x => |M3 i α x s|) ≤ Cend) :
    (1 / (2 ^ Module.finrank (ZMod 2) W : ℝ)) *
      ∑ ξ ∈ subFinset W,
        ∏ i : Suffix,
          (∑ α : ι, ∑ s0 : Fin 4, v0 i α s0 *
            ∑ s1 : Fin 4, |M0 i α (ξ (i, 0)) s0 s1| *
              ∑ s2 : Fin 4, |M1 i α (ξ (i, 1)) s1 s2| *
                ∑ s3 : Fin 4, |M2 i α (ξ (i, 2)) s2 s3| * |M3 i α (ξ (i, 3)) s3|) ≤
      B ^ Module.finrank (ZMod 2) W * (mass * Cstep ^ 3 * Cend) ^ 394 := by
  let wordChain (i : Suffix) (ξ : ∀ p : Suffix × Fin 4, blk2221Type p.2 → ZMod 2) : ℝ :=
    ∑ α : ι, ∑ s0 : Fin 4, v0 i α s0 *
      ∑ s1 : Fin 4, |M0 i α (ξ (i, 0)) s0 s1| *
        ∑ s2 : Fin 4, |M1 i α (ξ (i, 1)) s1 s2| *
          ∑ s3 : Fin 4, |M2 i α (ξ (i, 2)) s2 s3| * |M3 i α (ξ (i, 3)) s3|
  have hind : ∀ (S : Finset Suffix)
      (U : Submodule (ZMod 2) (∀ p : Suffix × Fin 4, blk2221Type p.2 → ZMod 2))
      (_ : ∀ ξ ∈ U, ∀ p, p.1 ∉ S → ξ p = 0)
      (u : ∀ p : Suffix × Fin 4, blk2221Type p.2 → ZMod 2),
      (1 / (2 ^ Module.finrank (ZMod 2) U : ℝ)) *
        ∑ ξ ∈ subFinset U, ∏ i ∈ S, wordChain i (u + ξ) ≤
      B ^ Module.finrank (ZMod 2) U * (mass * Cstep ^ 3 * Cend) ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro U hsupp u
      have hzero : ∀ ξ ∈ U, ξ = 0 := fun ξ hξ => funext fun p => hsupp ξ hξ p (Finset.notMem_empty _)
      have hUbot : U = ⊥ := le_antisymm (fun ξ hξ => (hzero ξ hξ).symm ▸ (⊥ : Submodule _ _).zero_mem) bot_le
      subst hUbot
      have hdim : Module.finrank (ZMod 2) (⊥ : Submodule (ZMod 2) (∀ p : Suffix × Fin 4, blk2221Type p.2 → ZMod 2)) = 0 :=
        finrank_bot _ _
      have hcard : (subFinset (⊥ : Submodule (ZMod 2) (∀ p : Suffix × Fin 4, blk2221Type p.2 → ZMod 2))).card = 1 := by
        rw [card_subFinset, hdim, pow_zero]
      simp [hdim, hcard]
    | @insert a t hat ih =>
      intro U hsupp u
      rw [Finset.card_insert_of_notMem hat, pow_succ']
      set tailVal : ℝ := (mass * Cstep ^ 3 * Cend) ^ t.card
      have htv : 0 ≤ tailVal := by positivity
      have hpull0 :
          (1 / (2 ^ Module.finrank (ZMod 2) U : ℝ)) *
            ∑ ξ ∈ subFinset U, ∏ i ∈ insert a t, wordChain i (u + ξ) =
          ∑ α : ι, ∑ s0 : Fin 4, v0 a α s0 *
            ((1 / (2 ^ Module.finrank (ZMod 2) U : ℝ)) *
              ∑ ξ ∈ subFinset U,
                ∑ s1 : Fin 4, |M0 a α ((u + ξ) (a, 0)) s0 s1| *
                  ((∑ s2 : Fin 4, |M1 a α ((u + ξ) (a, 1)) s1 s2| *
                    ∑ s3 : Fin 4, |M2 a α ((u + ξ) (a, 2)) s2 s3| * |M3 a α ((u + ξ) (a, 3)) s3|) *
                  ∏ i ∈ t, wordChain i (u + ξ))) := by
        have hrew : ∀ ξ ∈ subFinset U, (∏ i ∈ insert a t, wordChain i (u + ξ)) =
            ∑ α : ι, ∑ s0 : Fin 4, v0 a α s0 *
              ∑ s1 : Fin 4, |M0 a α ((u + ξ) (a, 0)) s0 s1| *
                ((∑ s2 : Fin 4, |M1 a α ((u + ξ) (a, 1)) s1 s2| *
                  ∑ s3 : Fin 4, |M2 a α ((u + ξ) (a, 2)) s2 s3| * |M3 a α ((u + ξ) (a, 3)) s3|) *
                ∏ i ∈ t, wordChain i (u + ξ)) := by
          intro ξ _
          rw [Finset.prod_insert hat, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s0 _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          refine congrArg (v0 a α s0 * ·) (Finset.sum_congr rfl fun s1 _ => by ring)
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s0 _ => ?_
        rw [← Finset.mul_sum]; ring
      rw [hpull0]
      have hterm0 (α : ι) (s0 : Fin 4) :
          (1 / (2 ^ Module.finrank (ZMod 2) U : ℝ)) *
            ∑ ξ ∈ subFinset U,
              ∑ s1 : Fin 4, |M0 a α ((u + ξ) (a, 0)) s0 s1| *
                ((∑ s2 : Fin 4, |M1 a α ((u + ξ) (a, 1)) s1 s2| *
                  ∑ s3 : Fin 4, |M2 a α ((u + ξ) (a, 2)) s2 s3| * |M3 a α ((u + ξ) (a, 3)) s3|) *
                ∏ i ∈ t, wordChain i (u + ξ)) ≤
          B ^ Module.finrank (ZMod 2) U * (Cstep ^ 3 * Cend * tailVal) := by
        have hp0 := coset_peel_rowsum U (a, 0) u
          (fun x s1 => |M0 a α x s0 s1|) (fun _ _ => abs_nonneg _)
          (fun s1 y => (∑ s2 : Fin 4, |M1 a α (y (a, 1)) s1 s2| *
            ∑ s3 : Fin 4, |M2 a α (y (a, 2)) s2 s3| * |M3 a α (y (a, 3)) s3|) *
            ∏ i ∈ t, wordChain i y)
          (B := B) (C := Cstep ^ 2 * Cend * tailVal) hB (by positivity)
          (fun K1 w1 s1 hK1U hK1z => by
            have hrew1 : ∀ κ ∈ subFinset K1,
                (∑ s2 : Fin 4, |M1 a α ((w1 + κ) (a, 1)) s1 s2| *
                  ∑ s3 : Fin 4, |M2 a α ((w1 + κ) (a, 2)) s2 s3| * |M3 a α ((w1 + κ) (a, 3)) s3|) *
                  ∏ i ∈ t, wordChain i (w1 + κ) =
                ∑ s2 : Fin 4, |M1 a α ((w1 + κ) (a, 1)) s1 s2| *
                  ((∑ s3 : Fin 4, |M2 a α ((w1 + κ) (a, 2)) s2 s3| * |M3 a α ((w1 + κ) (a, 3)) s3|) *
                  ∏ i ∈ t, wordChain i (w1 + κ)) := fun κ _ => by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s2 _ => by ring
            rw [Finset.sum_congr rfl hrew1]
            have hp1 := coset_peel_rowsum K1 (a, 1) w1
              (fun x s2 => |M1 a α x s1 s2|) (fun _ _ => abs_nonneg _)
              (fun s2 y => (∑ s3 : Fin 4, |M2 a α (y (a, 2)) s2 s3| * |M3 a α (y (a, 3)) s3|) *
                ∏ i ∈ t, wordChain i y)
              (B := B) (C := Cstep * Cend * tailVal) hB (by positivity)
              (fun K2 w2 s2 hK21 hK2z => by
                have hrew2 : ∀ κ ∈ subFinset K2,
                    (∑ s3 : Fin 4, |M2 a α ((w2 + κ) (a, 2)) s2 s3| * |M3 a α ((w2 + κ) (a, 3)) s3|) *
                      ∏ i ∈ t, wordChain i (w2 + κ) =
                    ∑ s3 : Fin 4, |M2 a α ((w2 + κ) (a, 2)) s2 s3| *
                      (|M3 a α ((w2 + κ) (a, 3)) s3| * ∏ i ∈ t, wordChain i (w2 + κ)) := fun κ _ => by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s3 _ => by ring
                rw [Finset.sum_congr rfl hrew2]
                have hp2 := coset_peel_rowsum K2 (a, 2) w2
                  (fun x s3 => |M2 a α x s2 s3|) (fun _ _ => abs_nonneg _)
                  (fun s3 y => |M3 a α (y (a, 3)) s3| * ∏ i ∈ t, wordChain i y)
                  (B := B) (C := Cend * tailVal) hB (by positivity)
                  (fun K3 w3 s3 hK32 hK3z => by
                    have hp3 := coset_peel_weighted K3 (a, 3) w3
                      (fun x => |M3 a α x s3|) (fun _ => abs_nonneg _)
                      (fun y => ∏ i ∈ t, wordChain i y)
                      (B := B) (C := tailVal) hB htv
                      (fun K4 w4 hK43 hK4z => by
                        refine ih K4 (fun ξ hξ p hp => ?_) w4
                        by_cases hpa : p.1 = a
                        · rcases p with ⟨i, j⟩
                          dsimp only at hpa; subst hpa
                          fin_cases j
                          · exact hK1z ξ (hK21 (hK32 (hK43 hξ)))
                          · exact hK2z ξ (hK32 (hK43 hξ))
                          · exact hK3z ξ (hK43 hξ)
                          · exact hK4z ξ hξ
                        · exact hsupp ξ (hK1U (hK21 (hK32 (hK43 hξ)))) p (by simp [hpa, hp]))
                    exact hp3.trans (mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right (h3 a α s3) htv) (by positivity)))
                refine hp2.trans ?_
                exact (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (h2 a α s2) (by positivity)) (by positivity)).trans_eq (by ring))
            refine hp1.trans ?_
            exact (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (h1 a α s1) (by positivity)) (by positivity)).trans_eq (by ring))
        refine hp0.trans ?_
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (h0 a α s0) (by positivity)) (by positivity)).trans_eq (by ring)
      refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun s0 _ =>
        mul_le_mul_of_nonneg_left (hterm0 α s0) (hv0 a α s0)).trans ?_
      simp_rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right (hv_mass a) (by positivity)).trans ?_
      exact le_of_eq (by ring)
  simpa only [Pi.zero_apply, zero_add, Finset.card_univ, Fintype.card_fin,
    show switched stock = 394 by rfl] using
    hind Finset.univ W (fun _ _ p hp => absurd (Finset.mem_univ p.1) hp) 0

end Circuit.FringeWide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

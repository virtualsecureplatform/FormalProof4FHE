module
public import FormalProof4FHE.TFHE.PBSPostLowDP
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.PostLow
open Double Triple.Dormant Transcript Harmonic
open TwoWeights (tuned)
open scoped Classical
open Letters (letter)

set_option exponentiation.threshold 250000
set_option maxRecDepth 20000

-- Exact GMP path-to-bit bounds (via QuarterMix.cost_of_nat_le)
theorem d2_nat_le : 1143648 ^ 2758 * 2 ^ 9282 ≤ 2 ^ (5399 * 12) := by decide +kernel
theorem d3_nat_le : 1713256096960 ^ 2758 * 2 ^ 12092 ≤ 2 ^ (5399 * 23) := by decide +kernel
theorem d4_unit_nat_le : 4394177710551003144 ^ 2758 * 2 ^ 12762 ≤ 2 ^ (5399 * 34) := by
  decide +kernel
theorem d4_pair_nat_le : 2134059785792 ^ 2758 * 2 ^ 16617 ≤ 2 ^ (5399 * 24) := by decide +kernel
theorem d5_unit_nat_le : 296219343194357762 ^ 2758 * 2 ^ 12695 ≤ 2 ^ (5399 * 32) := by
  decide +kernel
theorem d5_two_nat_le : 484889495407752 ^ 2758 * 2 ^ 16623 ≤ 2 ^ (5399 * 28) := by decide +kernel
theorem d5_pair_nat_le : 331272201321600 ^ 2758 * 2 ^ 18139 ≤ 2 ^ (5399 * 28) := by decide +kernel

theorem d2_cost :
    PhaseSum.cost (1 / 2 ^ 5415) (Fintype.card Z) 12 (1143648 ^ 2758) ≤ 1 / 2 ^ 9282 :=
  QuarterMix.cost_of_nat_le d2_nat_le

theorem d3_cost :
    PhaseSum.cost (1 / 2 ^ 5415) (Fintype.card Z) 23 (1713256096960 ^ 2758) ≤ 1 / 2 ^ 12092 :=
  QuarterMix.cost_of_nat_le d3_nat_le

theorem d4_unit_cost :
    PhaseSum.cost (1 / 2 ^ 5415) (Fintype.card Z) 34 (4394177710551003144 ^ 2758) ≤
      1 / 2 ^ 12762 :=
  QuarterMix.cost_of_nat_le d4_unit_nat_le

theorem d4_pair_cost :
    PhaseSum.cost (1 / 2 ^ 5415) (Fintype.card Z) 24 (2134059785792 ^ 2758) ≤ 1 / 2 ^ 16617 :=
  QuarterMix.cost_of_nat_le d4_pair_nat_le

theorem d5_unit_cost :
    PhaseSum.cost (1 / 2 ^ 5415) (Fintype.card Z) 32 (296219343194357762 ^ 2758) ≤
      1 / 2 ^ 12695 :=
  QuarterMix.cost_of_nat_le d5_unit_nat_le

theorem d5_two_cost :
    PhaseSum.cost (1 / 2 ^ 5415) (Fintype.card Z) 28 (484889495407752 ^ 2758) ≤ 1 / 2 ^ 16623 :=
  QuarterMix.cost_of_nat_le d5_two_nat_le

theorem d5_pair_cost :
    PhaseSum.cost (1 / 2 ^ 5415) (Fintype.card Z) 28 (331272201321600 ^ 2758) ≤ 1 / 2 ^ 18139 :=
  QuarterMix.cost_of_nat_le d5_pair_nat_le

theorem tail_map_eq {d n : ℕ} (hd : d ≤ 16) (q : Tuple n) (a : C d) (v : Fin n → C d)
    (hv : ∀ j, q j = point d hd (a * v j)) :
    (List.ofFn v).tail.map (fun x => point d hd (a * x)) = (List.ofFn q).tail := by
  have hq : q = (fun x => point d hd (a * x)) ∘ v := funext hv
  rw [hq, ← List.map_ofFn]
  cases List.ofFn v <;> rfl

theorem passes_of_lists {d r M n : ℕ} (hd : d ≤ 16) (hr : 0 < r) (b : ℝ)
    (q : Tuple n) (a : C d) (v : Fin n → C d) (ha : odd a)
    (hv : ∀ j, q j = point d hd (a * v j))
    (LV LW : List (C d)) (hLV : LV.length = r) (hLW : LW.length = r)
    (hsub : (LV ++ LW).Subperm (List.ofFn v).tail)
    (hpV : ∀ z : Pos d, paths LV z ≤ M) (hpW : ∀ z : Pos d, paths LW z ≤ M)
    (hcost : PhaseSum.cost (1 / 2 ^ 5415) (Fintype.card Z) r (M ^ 2758) ≤ b) :
    OrderBand.passes q b := by
  let V0 : Fin r → C d := fun i => LV[i.val]'(by rw [hLV]; exact i.isLt)
  let W0 : Fin r → C d := fun i => LW[i.val]'(by rw [hLW]; exact i.isLt)
  have hV0 : List.ofFn V0 = LV :=
    List.ext_getElem (by rw [List.length_ofFn, hLV]) fun i _ _ => by rw [List.getElem_ofFn]
  have hW0 : List.ofFn W0 = LW :=
    List.ext_getElem (by rw [List.length_ofFn, hLW]) fun i _ _ => by rw [List.getElem_ofFn]
  let V : Fin r → Z := input hd V0 a
  let W : Fin r → Z := input hd W0 a
  have hfibV : ShuffleSum.fibres (letter ∘ V) M :=
    transfer hd V0 a ha (bound V0 fun z => by rw [hV0]; exact hpV z)
  have hfibW : ShuffleSum.fibres (letter ∘ W) M :=
    transfer hd W0 a ha (bound W0 fun z => by rw [hW0]; exact hpW z)
  let fa : C d → Z := fun x => point d hd (a * x)
  have hmapV : List.ofFn V = LV.map fa := by
    have hm := List.map_ofFn (g := fa) (f := V0)
    rw [hV0] at hm
    exact hm.symm
  have hmapW : List.ofFn W = LW.map fa := by
    have hm := List.map_ofFn (g := fa) (f := W0)
    rw [hW0] at hm
    exact hm.symm
  have hsubZ : (List.ofFn V ++ List.ofFn W).Subperm (List.ofFn q).tail := by
    rw [hmapV, hmapW, ← List.map_append, ← tail_map_eq hd q a v hv]
    obtain ⟨l, hpl, hsl⟩ := hsub
    exact ⟨l.map fa, hpl.map fa, hsl.map fa⟩
  exact ⟨r, M, V, W, hr, hsubZ, hfibV, hfibW, hcost⟩

theorem passes_of_unit {d r M n : ℕ} (hd : d ≤ 16) (hr : 0 < r) (b : ℝ)
    (q : Tuple n) (a : C d) (v : Fin n → C d) (ha : odd a)
    (hv : ∀ j, q j = point d hd (a * v j))
    (hcnt : 2 * r ≤ (List.ofFn v).tail.count (1 : C d))
    (hpath : ∀ z : Pos d, paths (List.replicate r (1 : C d)) z ≤ M)
    (hcost : PhaseSum.cost (1 / 2 ^ 5415) (Fintype.card Z) r (M ^ 2758) ≤ b) :
    OrderBand.passes q b := by
  have hsub : (List.replicate r (1 : C d) ++ List.replicate r (1 : C d)).Subperm
      (List.ofFn v).tail := by
    rw [← List.replicate_add, show r + r = 2 * r by omega, List.subperm_iff_count]
    intro x
    by_cases hx : x = 1
    · subst hx; simp [hcnt]
    · rw [List.count_replicate, ite_eq_right (fun h => hx (beq_iff_eq.mp h).symm)]
      exact Nat.zero_le _
  exact passes_of_lists hd hr b q a v ha hv _ _ (List.length_replicate) (List.length_replicate)
    hsub hpath hpath hcost

theorem passes_of_good_filter {d g1 M n : ℕ} (hd : d ≤ 16) (b : ℝ)
    (q : Tuple n) (a : C d) (v : Fin n → C d) (p : C d → Bool)
    (hp1 : p 1 = false) (ha : odd a) (hv : ∀ j, q j = point d hd (a * v j))
    (h1 : 4 * g1 ≤ (List.ofFn v).tail.count (1 : C d))
    (hgood : 32 ≤ ((List.ofFn v).tail.filter p).length)
    (hpath : ∀ x : C d, p x = true → paths (row g1 (1 : C d) ++ row 8 x) 0 ≤ M)
    (hcost : PhaseSum.cost (1 / 2 ^ 5415) (Fintype.card Z) (2 * g1 + 16) (M ^ 2758) ≤ b) :
    OrderBand.passes q b := by
  let L0 := (List.ofFn v).tail
  let A := (L0.filter p).take 32
  have hA_len : A.length = 32 := by rw [List.length_take, min_eq_left hgood]
  have hA_p : ∀ x ∈ A, p x = true := fun x hx =>
    (List.mem_filter.mp (List.mem_of_mem_take hx)).2
  let LV := List.replicate (2 * g1) (1 : C d) ++ A.take 16
  let LW := List.replicate (2 * g1) (1 : C d) ++ A.drop 16
  have hLV : LV.length = 2 * g1 + 16 := by simp [LV, hA_len]
  have hLW : LW.length = 2 * g1 + 16 := by simp [LW, hA_len]
  have hsub_disj : (List.replicate (4 * g1) (1 : C d) ++ A).Subperm L0 := by
    rw [List.subperm_iff_count]
    intro x
    rw [List.count_append]
    by_cases hx : x = 1
    · subst hx
      have hnotA : (1 : C d) ∉ A := fun hm => by
        have ht := hA_p 1 hm
        rw [hp1] at ht
        exact Bool.noConfusion ht
      rw [List.count_eq_zero_of_not_mem hnotA, add_zero, List.count_replicate_self]
      exact h1
    · rw [List.count_replicate, ite_eq_right (fun h => hx (beq_iff_eq.mp h).symm), zero_add]
      have hs : A.Sublist L0 := (List.take_sublist 32 _).trans List.filter_sublist
      exact List.subperm_iff_count.mp hs.subperm x
  have hperm : (LV ++ LW).Perm (List.replicate (4 * g1) (1 : C d) ++ A) := by
    dsimp only [LV, LW]
    have h4 : List.replicate (2 * g1) (1 : C d) ++ List.replicate (2 * g1) (1 : C d) =
        List.replicate (4 * g1) (1 : C d) := by
      rw [← List.replicate_add]; congr 1; omega
    exact (cross _ _ _ _).trans (by rw [h4, List.take_append_drop])
  refine passes_of_lists hd (by omega : 0 < 2 * g1 + 16) b q a v ha hv LV LW hLV hLW
    (hperm.subperm.trans hsub_disj) ?_ ?_ hcost
  · intro z
    exact unit_single_step g1 z (A.take 16) (by rw [List.length_take, hA_len]; rfl)
      (fun x hx => hpath x (hA_p x (List.mem_of_mem_take hx)))
  · intro z
    exact unit_single_step g1 z (A.drop 16) (by rw [List.length_drop, hA_len])
      (fun x hx => hpath x (hA_p x (List.mem_of_mem_drop hx)))

-- Grid 1 emptiness (ZERO batch cost!) through n <= 5975
theorem grid1_rat_le :
    (2 : ℚ) ^ (5975 - 5268 + 63) * (49 / 32 : ℚ) ^ 5975 ≤
      (LevelSix.rational HalfWave.half) ^ 1106 := by
  decide +kernel

theorem grid1_empty {n : ℕ} (cs : Fin n → Cipher) (q : Tuple n)
    (hn : n ≤ 5975) (h : PostRank.remains cs)
    (hq : q ∈ TwoWeights.unpaid tuned cs) :
    ¬ Quarter.grid 1 q := by
  intro hg1
  have hres : q ∈ Harmonic.residual (requests cs) :=
    TwoWeights.subset tuned cs (Finset.mem_inter.mp hq).1
  have hnot0 : ¬ Quarter.grid 0 q := by
    intro hg0
    have hq0 : q = 0 := funext fun j => by
      have hd := hg0 j
      have hlt := (q j).isLt
      exact Fin.ext (Nat.eq_zero_of_dvd_of_lt hd hlt)
    exact ((Harmonic.mem _ _).mp hres).1 hq0
  have hsupp := PostRank.top_order_medium cs q h (by omega : n ≤ 8019) le_rfl (by decide) hres hnot0
  have hsupp_eq : Sparse.supp (fun j => (2 : Z) ^ (1 - 1) * q j) = Sparse.supp q := by
    ext j
    simp [Sparse.supp]
  rw [hsupp_eq] at hsupp
  have hgain_half : ∀ j ∈ Sparse.supp q,
      (LevelSix.rational HalfWave.half : ℝ) ≤ TwoWeights.gain tuned (q j) := by
    intro j hj
    have hne : q j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hd : 32768 ∣ (q j).val := hg1 j
    have hlt := (q j).isLt
    have hval : (q j).val = 32768 := by
      obtain ⟨k, hk⟩ := hd
      have hk0 : k ≠ 0 := fun h0 => hne (Fin.ext (by rw [hk, h0]; rfl))
      have hk1 : k = 1 := by omega
      rw [hk, hk1, mul_one]
    have heq : q j = HalfWave.half := Fin.ext hval
    rw [heq]
    exact LevelSix.bound HalfWave.half
  have hscale_ge : (LevelSix.rational HalfWave.half : ℝ) ^ 1106 ≤ TwoWeights.scale tuned q := by
    have hpos : (1 : ℝ) ≤ (LevelSix.rational HalfWave.half : ℝ) := by
      exact_mod_cast (le_max_left (1 : ℚ) _ : (1 : ℚ) ≤ LevelSix.rational HalfWave.half)
    have hprod_ge : (∏ _ ∈ Sparse.supp q, (LevelSix.rational HalfWave.half : ℝ)) ≤
        ∏ j : Fin n, TwoWeights.gain tuned (q j) := by
      have h1 : (∏ _ ∈ Sparse.supp q, (LevelSix.rational HalfWave.half : ℝ)) ≤
          ∏ j ∈ Sparse.supp q, TwoWeights.gain tuned (q j) := by
        gcongr with j hj
        exact hgain_half j hj
      have h2 : (∏ j ∈ Sparse.supp q, TwoWeights.gain tuned (q j)) ≤
          ∏ j : Fin n, TwoWeights.gain tuned (q j) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ (Sparse.supp q))]
        have hge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.univ \ Sparse.supp q, TwoWeights.gain tuned (q j) := by
          have h1eq : (1 : ℝ) = ∏ _ ∈ Finset.univ \ Sparse.supp q, (1 : ℝ) := by simp
          rw [h1eq]
          gcongr with j _
          exact TwoWeights.lower tuned (q j)
        have hnn : (0 : ℝ) ≤ ∏ j ∈ Sparse.supp q, TwoWeights.gain tuned (q j) :=
          Finset.prod_nonneg fun j _ => (TwoWeights.gain_pos tuned (q j)).le
        nlinarith
      exact h1.trans h2
    rw [Finset.prod_const] at hprod_ge
    exact (pow_le_pow_right₀ hpos hsupp).trans hprod_ge
  have hscale_lt : TwoWeights.scale tuned q < TwoWeights.limit tuned cs 1 :=
    (TwoWeights.inside tuned cs q hq).2 1 (by decide) hg1
  have hshort : ¬ Greedy.short cs := fun hs => h.1 (.inl (.inl hs))
  have hgap : Greedy.gaps cs ≤ 5975 - 5268 := by
    unfold Greedy.short at hshort
    unfold Greedy.gaps
    omega
  have hlim_le : TwoWeights.limit tuned cs 1 ≤
      (2 : ℝ) ^ (5975 - 5268 + 63) * (49 / 32 : ℝ) ^ 5975 := by
    unfold TwoWeights.limit
    rw [show 1 + tuned.val = (49 / 32 : ℝ) by change 1 + (17 : ℝ) / 32 = 49 / 32; norm_num,
      one_mul, ← mul_assoc, ← pow_add]
    gcongr
    · norm_num
    · norm_num
  have hrat_real : ((2 : ℝ) ^ (5975 - 5268 + 63) * (49 / 32 : ℝ) ^ 5975) ≤
      (LevelSix.rational HalfWave.half : ℝ) ^ 1106 := by
    have hq := Rat.cast_le (K := ℝ).mpr grid1_rat_le
    push_cast at hq
    exact hq
  linarith only [hscale_ge, hscale_lt, hlim_le, hrat_real]

-- Weighted grid sums (t = 1 for d = 2, 3, 4; t = 2 for d = 5)
def spell (d : ℕ) (hd : d ≤ 16) {n : ℕ} (b : Fin n → C d) : Tuple n :=
  fun j => point d hd (b j)

theorem spell_recover {d n : ℕ} (hd : d ≤ 16) (q : Tuple n) (hg : Quarter.grid d q) :
    spell d hd (fun j => Quarter.index d (q j)) = q :=
  funext fun j => reconstruct hd (q j) (hg j)

theorem sum_inv1_d2 :
    ∑ b : C 2, (LevelSix.rational (point 2 (by decide) b))⁻¹ ≤ (1223 / 1000 : ℚ) := by
  decide +kernel

theorem sum_inv1_d3 :
    ∑ b : C 3, (LevelSix.rational (point 3 (by decide) b))⁻¹ ≤ (409 / 250 : ℚ) := by
  decide +kernel

theorem sum_inv1_d4 :
    ∑ b : C 4, (LevelSix.rational (point 4 (by decide) b))⁻¹ ≤ (1313 / 500 : ℚ) := by
  decide +kernel

theorem sum_inv2_d5 :
    ∑ b : C 5, (LevelSix.rational (point 5 (by decide) b))⁻¹ ^ 2 ≤ (1829 / 1000 : ℚ) := by
  decide +kernel

def share1 {n : ℕ} (K : ℚ) (q : Tuple n) : ℝ :=
  (TwoWeights.scale tuned q)⁻¹ / ((K : ℝ) ^ n * 2 ^ 56)

def share2 {n : ℕ} (K : ℚ) (q : Tuple n) : ℝ :=
  (TwoWeights.scale tuned q)⁻¹ ^ 2 / ((K : ℝ) ^ n * 2 ^ 56)

theorem share1_nonneg {n : ℕ} {K : ℚ} (hK : 0 < K) (q : Tuple n) : 0 ≤ share1 K q := by
  have hs := TwoWeights.scale_pos tuned q
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  unfold share1
  positivity

theorem share2_nonneg {n : ℕ} {K : ℚ} (hK : 0 < K) (q : Tuple n) : 0 ≤ share2 K q := by
  have hs := TwoWeights.scale_pos tuned q
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  unfold share2
  positivity

theorem sum_share1 (d n : ℕ) (hd : d ≤ 16) (K : ℚ) (hK : 0 < K)
    (hsum : ∑ b : C d, (LevelSix.rational (point d hd b))⁻¹ ≤ K) :
    (∑ b : Fin n → C d, share1 K (spell d hd b)) ≤ 1 / 2 ^ 56 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hsumR : ∑ b : C d, ((LevelSix.rational (point d hd b) : ℝ))⁻¹ ≤ (K : ℝ) := by
    have hq := Rat.cast_le (K := ℝ).mpr hsum
    push_cast at hq
    exact hq
  have hcoord : ∑ b : C d, (TwoWeights.gain tuned (point d hd b))⁻¹ ≤ (K : ℝ) := by
    refine (Finset.sum_le_sum fun b _ => ?_).trans hsumR
    have hr_pos : (0 : ℝ) < (LevelSix.rational (point d hd b) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℚ) _))
    exact inv_anti₀ hr_pos (LevelSix.bound _)
  have hprod : ∑ b : Fin n → C d, (TwoWeights.scale tuned (spell d hd b))⁻¹ ≤ (K : ℝ) ^ n := by
    have hh := Fintype.prod_sum (fun (_ : Fin n) (i : C d) =>
      (TwoWeights.gain tuned (point d hd i))⁻¹)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
    have heq : (fun b : Fin n → C d => (TwoWeights.scale tuned (spell d hd b))⁻¹) =
        fun b => ∏ j : Fin n, (TwoWeights.gain tuned (point d hd (b j)))⁻¹ := by
      funext b
      unfold TwoWeights.scale spell
      rw [Finset.prod_inv_distrib]
    rw [heq, ← hh]
    exact pow_le_pow_left₀
      (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (TwoWeights.gain_pos tuned _).le) hcoord n
  unfold share1
  rw [← Finset.sum_div]
  refine (div_le_div_of_nonneg_right hprod (by positivity)).trans_eq ?_
  field_simp

theorem sum_share2 (d n : ℕ) (hd : d ≤ 16) (K : ℚ) (hK : 0 < K)
    (hsum : ∑ b : C d, (LevelSix.rational (point d hd b))⁻¹ ^ 2 ≤ K) :
    (∑ b : Fin n → C d, share2 K (spell d hd b)) ≤ 1 / 2 ^ 56 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hcoord : ∑ b : C d, (TwoWeights.gain tuned (point d hd b))⁻¹ ^ 2 ≤ (K : ℝ) := by
    refine (Finset.sum_le_sum fun b _ => LevelSix.major (point d hd b)).trans
      (by exact_mod_cast hsum)
  have hprod : ∑ b : Fin n → C d, (TwoWeights.scale tuned (spell d hd b))⁻¹ ^ 2 ≤ (K : ℝ) ^ n := by
    have hh := Fintype.prod_sum (fun (_ : Fin n) (i : C d) =>
      (TwoWeights.gain tuned (point d hd i))⁻¹ ^ 2)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
    have heq : (fun b : Fin n → C d => (TwoWeights.scale tuned (spell d hd b))⁻¹ ^ 2) =
        fun b => ∏ j : Fin n, (TwoWeights.gain tuned (point d hd (b j)))⁻¹ ^ 2 := by
      funext b
      unfold TwoWeights.scale spell
      rw [Finset.prod_pow, Finset.prod_inv_distrib]
    rw [heq, ← hh]
    exact pow_le_pow_left₀
      (Finset.sum_nonneg fun i _ => sq_nonneg _) hcoord n
  unfold share2
  rw [← Finset.sum_div]
  refine (div_le_div_of_nonneg_right hprod (by positivity)).trans_eq ?_
  field_simp

-- Exact rational gate-limit certificates for d = 2, 3, 4, 5
theorem fit_d2 :
    (2 : ℚ) ^ (2 * (6780 - 5268) + 63) * (49 / 32 : ℚ) ^ 6780 *
      (1223 / 1000 : ℚ) ^ 6780 * 2 ^ 56 ≤ 2 ^ 9282 := by decide +kernel

theorem fit_d3 :
    (2 : ℚ) ^ (3 * (6422 - 5268) + 63) * (49 / 32 : ℚ) ^ 6422 *
      (409 / 250 : ℚ) ^ 6422 * 2 ^ 56 ≤ 2 ^ 12092 := by decide +kernel

theorem fit_d4 :
    (2 : ℚ) ^ (4 * (6253 - 5268) + 63) * (49 / 32 : ℚ) ^ 6253 *
      (1313 / 500 : ℚ) ^ 6253 * 2 ^ 56 ≤ 2 ^ 16617 := by decide +kernel

theorem fit_d5 :
    ((2 : ℚ) ^ (5 * (5837 - 5268) + 63) * (49 / 32 : ℚ) ^ 5837) ^ 2 *
      (1829 / 1000 : ℚ) ^ 5837 * 2 ^ 56 ≤ 2 ^ 18139 := by decide +kernel

theorem share1_ge_of_fit {n d g B : ℕ} {K : ℚ} (hd : d ≤ 16) (hK1 : (1 : ℚ) ≤ K)
    (cs : Fin n → Cipher) (q : Tuple n) (hn : n ≤ g)
    (hshort : ¬ Greedy.short cs) (hq : q ∈ TwoWeights.unpaid tuned cs) (hg : Quarter.grid d q)
    (hfit : (2 : ℚ) ^ (d * (g - 5268) + 63) * (49 / 32 : ℚ) ^ g * K ^ g * 2 ^ 56 ≤ 2 ^ B) :
    (1 / 2 ^ B : ℝ) ≤ share1 K q := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hK1)
  have hgap : Greedy.gaps cs ≤ g - 5268 := by
    unfold Greedy.short at hshort
    unfold Greedy.gaps
    omega
  have hscale : TwoWeights.scale tuned q ≤
      (2 : ℝ) ^ (d * (g - 5268) + 63) * (49 / 32 : ℝ) ^ g := by
    refine ((TwoWeights.inside tuned cs q hq).2 d hd hg).le.trans ?_
    unfold TwoWeights.limit
    rw [show 1 + tuned.val = (49 / 32 : ℝ) by change 1 + (17 : ℝ) / 32 = 49 / 32; norm_num,
      ← mul_assoc, ← pow_add]
    gcongr
    · norm_num
    · norm_num
  have hKn : (K : ℝ) ^ n ≤ (K : ℝ) ^ g :=
    pow_le_pow_right₀ (by exact_mod_cast hK1) hn
  have hreal : (2 : ℝ) ^ (d * (g - 5268) + 63) * (49 / 32 : ℝ) ^ g * (K : ℝ) ^ g * 2 ^ 56 ≤
      (2 : ℝ) ^ B := by
    have hq := Rat.cast_le (K := ℝ).mpr hfit
    push_cast at hq
    exact hq
  have hprod : TwoWeights.scale tuned q * ((K : ℝ) ^ n * 2 ^ 56) ≤ (2 : ℝ) ^ B := by
    have hs := (TwoWeights.scale_pos tuned q).le
    calc TwoWeights.scale tuned q * ((K : ℝ) ^ n * 2 ^ 56)
        = TwoWeights.scale tuned q * (K : ℝ) ^ n * 2 ^ 56 := by ring
      _ ≤ ((2 : ℝ) ^ (d * (g - 5268) + 63) * (49 / 32 : ℝ) ^ g) * (K : ℝ) ^ g * 2 ^ 56 := by
          gcongr
      _ ≤ (2 : ℝ) ^ B := hreal
  have hs := TwoWeights.scale_pos tuned q
  rw [share1, ← one_div, div_div]
  exact one_div_le_one_div_of_le (by positivity) hprod

theorem share2_ge_of_fit {n d g B : ℕ} {K : ℚ} (hd : d ≤ 16) (hK1 : (1 : ℚ) ≤ K)
    (cs : Fin n → Cipher) (q : Tuple n) (hn : n ≤ g)
    (hshort : ¬ Greedy.short cs) (hq : q ∈ TwoWeights.unpaid tuned cs) (hg : Quarter.grid d q)
    (hfit : ((2 : ℚ) ^ (d * (g - 5268) + 63) * (49 / 32 : ℚ) ^ g) ^ 2 * K ^ g * 2 ^ 56 ≤
      2 ^ B) :
    (1 / 2 ^ B : ℝ) ≤ share2 K q := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hK1)
  have hgap : Greedy.gaps cs ≤ g - 5268 := by
    unfold Greedy.short at hshort
    unfold Greedy.gaps
    omega
  have hscale : TwoWeights.scale tuned q ≤
      (2 : ℝ) ^ (d * (g - 5268) + 63) * (49 / 32 : ℝ) ^ g := by
    refine ((TwoWeights.inside tuned cs q hq).2 d hd hg).le.trans ?_
    unfold TwoWeights.limit
    rw [show 1 + tuned.val = (49 / 32 : ℝ) by change 1 + (17 : ℝ) / 32 = 49 / 32; norm_num,
      ← mul_assoc, ← pow_add]
    gcongr
    · norm_num
    · norm_num
  have hKn : (K : ℝ) ^ n ≤ (K : ℝ) ^ g :=
    pow_le_pow_right₀ (by exact_mod_cast hK1) hn
  have hreal : ((2 : ℝ) ^ (d * (g - 5268) + 63) * (49 / 32 : ℝ) ^ g) ^ 2 * (K : ℝ) ^ g * 2 ^ 56 ≤
      (2 : ℝ) ^ B := by
    have hq := Rat.cast_le (K := ℝ).mpr hfit
    push_cast at hq
    exact hq
  have hprod : (TwoWeights.scale tuned q) ^ 2 * ((K : ℝ) ^ n * 2 ^ 56) ≤ (2 : ℝ) ^ B := by
    have hs := (TwoWeights.scale_pos tuned q).le
    calc (TwoWeights.scale tuned q) ^ 2 * ((K : ℝ) ^ n * 2 ^ 56)
        = (TwoWeights.scale tuned q) ^ 2 * (K : ℝ) ^ n * 2 ^ 56 := by ring
      _ ≤ ((2 : ℝ) ^ (d * (g - 5268) + 63) * (49 / 32 : ℝ) ^ g) ^ 2 * (K : ℝ) ^ g * 2 ^ 56 := by
          gcongr
      _ ≤ (2 : ℝ) ^ B := hreal
  have hs := TwoWeights.scale_pos tuned q
  rw [share2, inv_pow, ← one_div, div_div]
  exact one_div_le_one_div_of_le (by positivity) hprod

-- Outlier pool MGF cardinality bounds
def outsideFlag {d : ℕ} (good : C d → Bool) (x : C d) : ℕ :=
  if good x then 1 else 0

theorem mgf_pool_card {d n W K : ℕ} (hW : 1 ≤ W) (good : C d → Bool) (base : ℚ)
    (hwt : ∑ x : C d, (1 / (W : ℚ)) ^ outsideFlag good x ≤ base) :
    (((Finset.univ : Finset (Fin n → C d)).filter fun v =>
        (∑ j, outsideFlag good (v j)) ≤ K).card : ℚ) ≤ (W : ℚ) ^ K * base ^ n := by
  let S := (Finset.univ : Finset (Fin n → C d)).filter fun v =>
    (∑ j, outsideFlag good (v j)) ≤ K
  have hWpos : (0 : ℚ) < W := by exact_mod_cast (by omega : 0 < W)
  have hW1 : (1 : ℚ) ≤ W := by exact_mod_cast hW
  have hprod : (∑ v : Fin n → C d, (1 / (W : ℚ)) ^ (∑ j, outsideFlag good (v j))) ≤ base ^ n := by
    have he := Fintype.prod_sum (fun (_ : Fin n) (x : C d) =>
      (1 / (W : ℚ)) ^ outsideFlag good x)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
    have hsum : (∑ v : Fin n → C d, (1 / (W : ℚ)) ^ (∑ j, outsideFlag good (v j))) =
        (∑ x : C d, (1 / (W : ℚ)) ^ outsideFlag good x) ^ n := by
      simp only [← Finset.prod_pow_eq_pow_sum]
      exact he.symm
    rw [hsum]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hwt n
  have hcard : (S.card : ℚ) = ∑ _ ∈ S, (1 : ℚ) := by simp
  rw [hcard]
  refine le_trans (b := (W : ℚ) ^ K * ∑ v ∈ S, (1 / (W : ℚ)) ^ (∑ j, outsideFlag good (v j))) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_right₀ hW1 (Finset.mem_filter.mp hv).2
  exact mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => by positivity).trans hprod)
    (by positivity)

def spelling (d : ℕ) (hd : d ≤ 16) {n : ℕ} (p : C d × (Fin n → C d)) : Tuple n :=
  fun j => point d hd (p.1 * p.2 j)

def rawPool4 (n : ℕ) : Finset (Tuple n) :=
  (Finset.univ ×ˢ ((Finset.univ : Finset (Fin n → C 4)).filter fun v =>
    (∑ j, outsideFlag (fun x => !isBad4 x) (v j)) ≤ 32)).image (spelling 4 (by decide))

def rawPool5B (n : ℕ) : Finset (Tuple n) :=
  (Finset.univ ×ˢ ((Finset.univ : Finset (Fin n → C 5)).filter fun v =>
    (∑ j, outsideFlag (fun x => !isBad5 x) (v j)) ≤ 32)).image (spelling 5 (by decide))

def rawPool5C (n : ℕ) : Finset (Tuple n) :=
  (Finset.univ ×ˢ ((Finset.univ : Finset (Fin n → C 5)).filter fun v =>
    (∑ j, outsideFlag (fun x => !isBad5Core x) (v j)) ≤ 63)).image (spelling 5 (by decide))

theorem wt_pool4 :
    ∑ x : C 4, (1 / (512 : ℚ)) ^ outsideFlag (fun y => !isBad4 y) x ≤ 515 / 128 := by
  decide +kernel

theorem wt_pool5B :
    ∑ x : C 5, (1 / (1024 : ℚ)) ^ outsideFlag (fun y => !isBad5 y) x ≤ 3085 / 512 := by
  decide +kernel

theorem wt_pool5C :
    ∑ x : C 5, (1 / (512 : ℚ)) ^ outsideFlag (fun y => !isBad5Core y) x ≤ 519 / 128 := by
  decide +kernel

theorem pool4_num :
    (16 : ℚ) * (512 : ℚ) ^ 32 * (515 / 128 : ℚ) ^ 6100 ≤ 2 ^ 12544 := by decide +kernel

theorem pool5B_num :
    (32 : ℚ) * (1024 : ℚ) ^ 32 * (3085 / 512 : ℚ) ^ 5837 ≤ 2 ^ 15450 := by decide +kernel

theorem pool5C_num :
    (32 : ℚ) * (512 : ℚ) ^ 63 * (519 / 128 : ℚ) ^ 5837 ≤ 2 ^ 12362 := by decide +kernel

theorem rawPool4_card {n : ℕ} (hn : n ≤ 6100) : (rawPool4 n).card ≤ 2 ^ 12544 := by
  have hq : ((rawPool4 n).card : ℚ) ≤ 2 ^ 12544 := by
    refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul,
      show ((2 ^ 4 : ℕ) : ℚ) = 16 by norm_num]
    refine (mul_le_mul_of_nonneg_left (mgf_pool_card (by decide) _ _ wt_pool4)
      (by positivity)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn) (by positivity)).trans
      pool4_num
  exact_mod_cast hq

theorem rawPool5B_card {n : ℕ} (hn : n ≤ 5837) : (rawPool5B n).card ≤ 2 ^ 15450 := by
  have hq : ((rawPool5B n).card : ℚ) ≤ 2 ^ 15450 := by
    refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul,
      show ((2 ^ 5 : ℕ) : ℚ) = 32 by norm_num]
    refine (mul_le_mul_of_nonneg_left (mgf_pool_card (by decide) _ _ wt_pool5B)
      (by positivity)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn) (by positivity)).trans
      pool5B_num
  exact_mod_cast hq

theorem rawPool5C_card {n : ℕ} (hn : n ≤ 5837) : (rawPool5C n).card ≤ 2 ^ 12362 := by
  have hq : ((rawPool5C n).card : ℚ) ≤ 2 ^ 12362 := by
    refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul,
      show ((2 ^ 5 : ℕ) : ℚ) = 32 by norm_num]
    refine (mul_le_mul_of_nonneg_left (mgf_pool_card (by decide) _ _ wt_pool5C)
      (by positivity)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn) (by positivity)).trans
      pool5C_num
  exact_mod_cast hq

end Circuit.PostLow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

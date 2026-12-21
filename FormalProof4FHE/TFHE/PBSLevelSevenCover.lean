module
public import FormalProof4FHE.TFHE.PBSLevelSevenWitness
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
open TwoWeights (tuned)
open Letters (places)
variable {n : ℕ}
set_option exponentiation.threshold 250000
set_option maxRecDepth 20000

theorem m1_pow_le : M1_cap ^ 2758 ≤ 2 ^ 189283 := by decide +kernel
theorem m2_pow_le : M2_cap ^ 2758 ≤ 2 ^ 193120 := by decide +kernel
theorem charge7_le : OrderBand.chargeBound 5517 7 249 ≤ 2 ^ 26677 := by decide +kernel

theorem cost1 :
    PhaseSum.cost (1/2^5415) (Fintype.card Z) 40 (M1_cap^2758) ≤ 1/2^26677 := by
  have hm : ((M1_cap ^ 2758 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 189283 := by exact_mod_cast m1_pow_le
  unfold PhaseSum.cost
  have hc : (Fintype.card Z : ℝ) = 65536 := by norm_num [Fintype.card_fin]
  rw [hc]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  norm_num

theorem cost2 :
    PhaseSum.cost (1/2^5415) (Fintype.card Z) 40 (M2_cap^2758) ≤ 1/2^22840 := by
  have hm : ((M2_cap ^ 2758 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 193120 := by exact_mod_cast m2_pow_le
  unfold PhaseSum.cost
  have hc : (Fintype.card Z : ℝ) = 65536 := by norm_num [Fintype.card_fin]
  rw [hc]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  norm_num

theorem passes_mono {q : Tuple n} {b1 b2 : ℝ} (h : OrderBand.passes q b1) (hle : b1 ≤ b2) :
    OrderBand.passes q b2 := by
  obtain ⟨r, M, V, W, hr, hl, hv, hw, hc⟩ := h
  exact ⟨r, M, V, W, hr, hl, hv, hw, hc.trans hle⟩

theorem share7_ge (cs : Fin n → Cipher) (q : Tuple n) (hn : n ≤ 5517)
    (h : ¬ ParityWalk.lost cs) (hq : q ∈ TwoWeights.unpaid tuned cs) (hg : Quarter.grid 7 q) :
    (1 / 2^26677 : ℝ) ≤ OrderBand.share 7 q := by
  have hm : Greedy.gaps cs ≤ 5517 - 5268 := by
    rw [ParityWalk.lost, Greedy.short] at h
    unfold Greedy.gaps
    omega
  have hrat : OrderBand.chargeBound n 7 (Greedy.gaps cs) ≤ 2^26677 :=
    (OrderBand.increase (by decide : 7 ≤ 7) hn hm).trans charge7_le
  have hreal : (OrderBand.chargeBound n 7 (Greedy.gaps cs) : ℝ) ≤ (2 : ℝ)^26677 := by
    exact_mod_cast hrat
  rw [OrderBand.cast] at hreal
  have hlim := ((TwoWeights.inside tuned cs q hq).2 7 (by decide) hg).le
  have hsc : (TwoWeights.scale tuned q)^2 * OrderBand.factor n 7 * 2^56 ≤ 2^26677 := by
    refine le_trans ?_ hreal
    have hv := (TwoWeights.scale_pos tuned q).le
    unfold OrderBand.factor
    gcongr
  have hpos := TwoWeights.scale_pos tuned q
  rw [OrderBand.share, inv_pow, ←one_div, div_div, ←mul_assoc]
  exact one_div_le_one_div_of_le (by unfold OrderBand.factor; positivity) hsc

def spelling (p : C × (Fin n → C)) : Tuple n := fun j => point (p.1 * p.2 j)
def twice (q : Tuple n) : Tuple n := fun j => 2 * q j

def rest1 (idx : Fin 81) (v : Fin n → C) : ℕ := ∑ j, outsideMask (masks1 idx) (v j)
def rest2 (idx : Fin 56) (v : Fin n → C) : ℕ := ∑ j, outsideMask (masks2 idx) (v j)

def short1 (n : ℕ) (idx : Fin 81) : Finset (Fin n → C) :=
  Finset.univ.filter fun v => rest1 idx v ≤ 63

def short2 (n : ℕ) (idx : Fin 56) : Finset (Fin n → C) :=
  Finset.univ.filter fun v => rest2 idx v ≤ 63

def pool1 (n : ℕ) : Finset (Tuple n) :=
  Finset.univ.biUnion fun idx : Fin 81 => (Finset.univ ×ˢ short1 n idx).image spelling

def pool2 (n : ℕ) : Finset (Tuple n) :=
  Finset.univ.biUnion fun idx : Fin 56 =>
    (Finset.univ ×ˢ short2 n idx).image (fun p => twice (spelling p))

def menu1 (n : ℕ) : Finset (Tuple n) :=
  (pool1 n).filter fun q => OrderBand.passes q (1/2^22840)

def menu2 (n : ℕ) : Finset (Tuple n) :=
  (pool2 n).filter MixedCount.useful

theorem short1_bound (n : ℕ) (idx : Fin 81) :
    ((short1 n idx).card : ℚ) ≤ 512^63 * (519/32 : ℚ)^n := by
  have hprod : (∑ v : Fin n → C, (1/512 : ℚ) ^ rest1 idx v) ≤ (519/32 : ℚ)^n := by
    have he := Fintype.prod_sum (fun (_ : Fin n) (x : C) => (1/512 : ℚ) ^ outsideMask (masks1 idx) x)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
    have hsum : (∑ v : Fin n → C, (1/512 : ℚ) ^ rest1 idx v) =
        (∑ x : C, (1/512 : ℚ) ^ outsideMask (masks1 idx) x) ^ n := by
      simp only [rest1, ←Finset.prod_pow_eq_pow_sum]
      exact he.symm
    rw [hsum]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (mask1_weight idx) n
  have hcard : ((short1 n idx).card : ℚ) = ∑ _ ∈ short1 n idx, (1 : ℚ) := by simp
  rw [hcard]
  refine le_trans (b := (512 : ℚ)^63 * ∑ v ∈ short1 n idx, (1/512 : ℚ) ^ rest1 idx v) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [one_div, inv_pow, ←div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hv).2
  exact mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity).trans hprod)
    (by positivity)

theorem short2_bound (n : ℕ) (idx : Fin 56) :
    ((short2 n idx).card : ℚ) ≤ 1024^63 * (9335/1024 : ℚ)^n := by
  have hprod : (∑ v : Fin n → C, (1/1024 : ℚ) ^ rest2 idx v) ≤ (9335/1024 : ℚ)^n := by
    have he := Fintype.prod_sum (fun (_ : Fin n) (x : C) => (1/1024 : ℚ) ^ outsideMask (masks2 idx) x)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
    have hsum : (∑ v : Fin n → C, (1/1024 : ℚ) ^ rest2 idx v) =
        (∑ x : C, (1/1024 : ℚ) ^ outsideMask (masks2 idx) x) ^ n := by
      simp only [rest2, ←Finset.prod_pow_eq_pow_sum]
      exact he.symm
    rw [hsum]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (mask2_weight idx) n
  have hcard : ((short2 n idx).card : ℚ) = ∑ _ ∈ short2 n idx, (1 : ℚ) := by simp
  rw [hcard]
  refine le_trans (b := (1024 : ℚ)^63 * ∑ v ∈ short2 n idx, (1/1024 : ℚ) ^ rest2 idx v) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [one_div, inv_pow, ←div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hv).2
  exact mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity).trans hprod)
    (by positivity)

theorem card_menu1 (hn : n ≤ 5517) : (menu1 n).card ≤ 2^22757 := by
  have h1 : (menu1 n).card ≤ ∑ idx : Fin 81, 128 * (short1 n idx).card := by
    refine (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le).trans ?_)
    refine Finset.sum_le_sum fun idx _ => ?_
    have hi := Finset.card_image_le (s := (Finset.univ : Finset C) ×ˢ short1 n idx) (f := spelling)
    simpa [Finset.card_product] using hi
  have hq : ((menu1 n).card : ℚ) ≤ 2^22757 := by
    refine (Nat.cast_le.mpr h1).trans ?_
    push_cast
    refine (Finset.sum_le_sum fun idx _ =>
      mul_le_mul_of_nonneg_left
        ((short1_bound n idx).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 519/32) hn) (by positivity)))
        (by norm_num : (0 : ℚ) ≤ 128)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (by decide +kernel : (81 : ℚ) * (128 * (512^63 * (519/32 : ℚ)^5517)) ≤ 2^22757)
  exact_mod_cast hq

theorem card_menu2 (hn : n ≤ 5517) : (menu2 n).card ≤ 2^18234 := by
  have h1 : (menu2 n).card ≤ ∑ idx : Fin 56, 128 * (short2 n idx).card := by
    refine (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le).trans ?_)
    refine Finset.sum_le_sum fun idx _ => ?_
    have hi := Finset.card_image_le (s := (Finset.univ : Finset C) ×ˢ short2 n idx)
      (f := fun p => twice (spelling p))
    simpa [Finset.card_product] using hi
  have hq : ((menu2 n).card : ℚ) ≤ 2^18234 := by
    refine (Nat.cast_le.mpr h1).trans ?_
    push_cast
    refine (Finset.sum_le_sum fun idx _ =>
      mul_le_mul_of_nonneg_left
        ((short2_bound n idx).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 9335/1024) hn) (by positivity)))
        (by norm_num : (0 : ℚ) ≤ 128)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (by decide +kernel : (56 : ℚ) * (128 * (1024^63 * (9335/1024 : ℚ)^5517)) ≤ 2^18234)
  exact_mod_cast hq

theorem doubled_grid6 (q : Tuple n) (hg : Quarter.grid 7 q) : Quarter.grid 6 (twice q) := by
  intro j
  rw [twice, ←reconstruct (q j) (hg j)]
  exact (by decide +kernel : ∀ b : C, 2^(16-6) ∣ (2 * point b).val) _

theorem doubled_not_grid5 (q : Tuple n) (hg : Quarter.grid 7 q) (hu : ¬ Quarter.grid 6 q) :
    ¬ Quarter.grid 5 (twice q) := by
  intro h5
  refine hu fun j => ?_
  have hj := h5 j
  rw [twice] at hj
  rw [←reconstruct (q j) (hg j)] at hj ⊢
  exact (by decide +kernel : ∀ b : C, 2^(16-5) ∣ (2 * point b).val → 2^(16-6) ∣ (point b).val) _ hj

theorem doubled_residual (cs : Fin n → Cipher) (q : Tuple n)
    (hq : q ∈ Harmonic.residual (requests cs)) (hg : Quarter.grid 7 q)
    (hu : ¬ Quarter.grid 6 q) : twice q ∈ Harmonic.residual (requests cs) := by
  apply (Harmonic.mem _ _).mpr
  refine ⟨?_, fun d => ?_⟩
  · intro he
    refine hu fun j => ?_
    have hx : 2 * q j = 0 := congrFun he j
    rw [←reconstruct (q j) (hg j)] at hx ⊢
    exact (by decide +kernel : ∀ b : C, 2 * point b = 0 → 2^(16-6) ∣ (point b).val) _ hx
  have hh := ((Harmonic.mem _ _).mp hq).2 d
  simpa only [Harmonic.dot, twice, Finset.mul_sum, ←mul_assoc, mul_zero] using
    congrArg (fun a : Z => (2 : Z) * a) hh

theorem split7 (cs : Fin n → Cipher) (q : Tuple n) (hn : n ≤ 5517)
    (h : OrderBand.remains cs) (hq : q ∈ LevelSix.finer cs) (hg : Quarter.grid 7 q) :
    Letters.event cs (menu1 n) ∨ Letters.event cs (menu2 n) := by
  obtain ⟨hunp, hu6⟩ := Finset.mem_filter.mp hq
  have hr := (RelationBands.remaining cs q (TwoWeights.inside tuned cs q hunp).1).1
  obtain ⟨a, ha, hc⟩ := uniform q hg (active cs q hn h.2.1 hr hg hu6)
  obtain ⟨v, hv⟩ := relative q a ha hg
  have hsp : spelling (a, v) = q := funext fun j => (hv j).symm
  rcases dichotomy q a v good65_1 M1_cap (1/2^26677) masks1 tree1
      good1_symm good1_irrefl good1_bound cost1 tree1_ok mask1_has_one ha hv hc with hp1 | ⟨idx1, hr1⟩
  · exfalso
    exact OrderBand.escape cs q h le_rfl (by decide) hr hg
      (passes_mono hp1 (share7_ge cs q hn h.2.1 hunp hg))
  have hpool1 : q ∈ pool1 n := by
    refine Finset.mem_biUnion.mpr ⟨idx1, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨(a, v),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩⟩,
      hsp⟩
  rcases dichotomy q a v good65_2 M2_cap (1/2^22840) masks2 tree2
      good2_symm good2_irrefl good2_bound cost2 tree2_ok mask2_has_one ha hv hc with hp2 | ⟨idx2, hr2⟩
  · exact .inl ⟨q, Finset.mem_filter.mpr ⟨hpool1, hp2⟩, hr⟩
  · right
    have hr_tw := doubled_residual cs q hr hg hu6
    have huse := (OrderBand.sixtyFour cs (twice q) h hn hr_tw
      (doubled_grid6 q hg) (doubled_not_grid5 q hg hu6)).1
    have hpool2 : twice q ∈ pool2 n := by
      refine Finset.mem_biUnion.mpr ⟨idx2, Finset.mem_univ _, ?_⟩
      exact Finset.mem_image.mpr ⟨(a, v),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩⟩,
        congrArg twice hsp⟩
    exact ⟨twice q, Finset.mem_filter.mpr ⟨hpool2, huse⟩, hr_tw⟩
end Circuit.LevelSeven
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

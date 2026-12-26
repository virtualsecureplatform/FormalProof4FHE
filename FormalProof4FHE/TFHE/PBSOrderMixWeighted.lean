module
public import FormalProof4FHE.TFHE.PBSQuarterMixTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OrderMixWeighted
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open ShuffleSum (mix forces cap fibres disp unitMass group increments shuffled tracks product)
open PhaseSum (walk weight regular)
open Pivot (Site)
open Letters (places letter)
open PhaseSum (parallel)

set_option exponentiation.threshold 150000
set_option maxRecDepth 20000

section WeightedAMGM
variable {B A : Type} [Fintype B] [AddCommGroup A]

/-- Weighted AM-GM upgrade of `OrderMix.pair`: when the two disjoint blocks
have distinct fibre bounds `MV` and `MW`, the pair forces the geometric mean
`√(MV * MW)` instead of `max MV MW`. -/
theorem pair_weighted {r MV MW : ℕ} (hV : 0 < MV) (hW : 0 < MW)
    (V W : Fin r → B → A) (z u : A)
    (hv : fibres V MV) (hw : fibres W MW)
    (p q : (Fin r → B) → ℝ) (hp : unitMass p) (hq : unitMass q) :
    ShuffleSum.mix (disp V) p (ShuffleSum.mix (disp W) q (fun a => flag (a = u))) z ≤
      Real.sqrt ((MV : ℝ) * (MW : ℝ)) := by
  have hMVpos : (0 : ℝ) < (MV : ℝ) := Nat.cast_pos.mpr hV
  have hMWpos : (0 : ℝ) < (MW : ℝ) := Nat.cast_pos.mpr hW
  let α : ℝ := Real.sqrt ((MW : ℝ) / (MV : ℝ))
  let β : ℝ := Real.sqrt ((MV : ℝ) / (MW : ℝ))
  have hαβ : α * β = 1 := by
    dsimp only [α, β]
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : (MW : ℝ) / (MV : ℝ) * ((MV : ℝ) / (MW : ℝ)) = 1 := by field_simp
    rw [h1, Real.sqrt_one]
  have hαM : α * (MV : ℝ) = Real.sqrt ((MV : ℝ) * (MW : ℝ)) := by
    dsimp only [α]
    rw [Real.sqrt_div hMWpos.le]
    have h1 : Real.sqrt (MW : ℝ) / Real.sqrt (MV : ℝ) * (MV : ℝ) =
        Real.sqrt (MW : ℝ) * Real.sqrt (MV : ℝ) := by
      rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hMVpos).ne']
      have hsq := Real.mul_self_sqrt hMVpos.le
      rw [mul_assoc, hsq]
    rw [h1, ← Real.sqrt_mul hMWpos.le, mul_comm]
  have hβM : β * (MW : ℝ) = Real.sqrt ((MV : ℝ) * (MW : ℝ)) := by
    dsimp only [β]
    rw [Real.sqrt_div hMVpos.le]
    have h1 : Real.sqrt (MV : ℝ) / Real.sqrt (MW : ℝ) * (MW : ℝ) =
        Real.sqrt (MV : ℝ) * Real.sqrt (MW : ℝ) := by
      rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hMWpos).ne']
      have hsq := Real.mul_self_sqrt hMWpos.le
      rw [mul_assoc, hsq]
    rw [h1, ← Real.sqrt_mul hMVpos.le]
  have ht (a b : Fin r → B) :
      2 * (p a * (q b * flag (z + disp V a + disp W b = u))) ≤
        β * p a ^ 2 * flag (z + disp V a + disp W b = u) +
        α * q b ^ 2 * flag (z + disp W b + disp V a = u) := by
    rw [add_right_comm z (disp V a)]
    have hsq : 0 ≤ (Real.sqrt β * p a - Real.sqrt α * q b) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt β * Real.sqrt α = 1 := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ β), mul_comm β α, hαβ, Real.sqrt_one]
    have hβ0 : 0 ≤ β := by positivity
    have hα0 : 0 ≤ α := by positivity
    have hfl : 0 ≤ flag (z + disp W b + disp V a = u) := flag_nonneg _
    have hexp : 2 * (p a * q b) ≤ β * p a ^ 2 + α * q b ^ 2 := by
      have h1 : 0 ≤ β * p a ^ 2 - 2 * (Real.sqrt β * Real.sqrt α) * (p a * q b) + α * q b ^ 2 := by
        nlinarith [hsq, Real.sq_sqrt hβ0, Real.sq_sqrt hα0]
      rw [hmul] at h1
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hexp hfl]
  rw [← mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  simp only [ShuffleSum.mix, Finset.mul_sum]
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ht a b).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => α * q b ^ 2 * flag (z + disp W b + disp V a = u)), two_mul]
  have hs1 : (∑ a, ∑ b, β * p a ^ 2 * flag (z + disp V a + disp W b = u)) ≤
      β * (MW : ℝ) := by
    have hrew : (∑ a, ∑ b, β * p a ^ 2 * flag (z + disp V a + disp W b = u)) =
        β * ∑ a, ∑ b, p a ^ 2 * flag (z + disp V a + disp W b = u) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (OrderMix.side V W z u hw p hp) (by positivity)
  have hs2 : (∑ b, ∑ a, α * q b ^ 2 * flag (z + disp W b + disp V a = u)) ≤
      α * (MV : ℝ) := by
    have hrew : (∑ b, ∑ a, α * q b ^ 2 * flag (z + disp W b + disp V a = u)) =
        α * ∑ b, ∑ a, q b ^ 2 * flag (z + disp W b + disp V a = u) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (OrderMix.side W V z u hv q hq) (by positivity)
  linarith only [hs1, hs2, hαM, hβM]

theorem force_pair_weighted {r MV MW : ℕ} (hV : 0 < MV) (hW : 0 < MW)
    (V W : Fin r → B → A) (u : A) (hv : fibres V MV) (hw : fibres W MW) :
    forces (List.ofFn V ++ List.ofFn W) (fun a => flag (a = u))
      (Real.sqrt ((MV : ℝ) * (MW : ℝ))) := by
  apply group
  intro p hp
  rw [← List.append_nil (List.ofFn W)]
  apply group
  intro q hq z
  have h := pair_weighted hW hV W V z u hw hv q p hq hp
  rwa [mul_comm (MW : ℝ) (MV : ℝ)] at h

theorem bound_weighted {X S Y Q : Type} [Fintype X] [Fintype S] [Nonempty X]
    (sample : S → X → Y) (state : Y → S) (label : Y → B)
    {e : ℝ} (hr : regular sample label e) (he : 0 ≤ e)
    (v : Q → B → A) (L : List Q) {r MV MW : ℕ} (hV : 0 < MV) (hW : 0 < MW)
    (V W : Fin r → Q)
    (hl : (List.ofFn V ++ List.ofFn W).Subperm L)
    (hv : fibres (v ∘ V) MV) (hw : fibres (v ∘ W) MW)
    (s : S) (z u : A) :
    weight sample state (increments label v L) s z u ≤
      (e * Fintype.card S) ^ r * Real.sqrt ((MV : ℝ) * (MW : ℝ)) := by
  have hf := force_pair_weighted hV hW (v ∘ V) (v ∘ W) u hv hw
  rw [← List.map_ofFn, ← List.map_ofFn, ← List.map_append] at hf
  have hs := shuffled sample state label hr he v hl _ (Real.sqrt_nonneg _) _ hf s z
  rw [List.length_append, List.length_ofFn, List.length_ofFn, ← two_mul, pow_mul,
    Real.sq_sqrt (by positivity)] at hs
  exact hs

end WeightedAMGM

section TightTape

/-- Tightened exceptional tape condition using `Letters.maximum` (which sums
only over `p : Z` for `reuse = true`, and uses `Pair.mean_cost ≤ 0.867/2^5465`),
improving the per-step collision energy from `1/2^5415` to `1/2^5417` (+2 bits/step)
within the same `228/2^40` Markov budget as `Greedy.bad`. -/
def coolTight (s : Setup stock) (t : Twiddles) (r : RowWords) (V : RingTape) : Prop :=
  Letters.maximum t s r V ≤ 1 / 2 ^ 5417

theorem mean_tight (t : Twiddles) (s : Setup stock) (r : RowWords) :
    (𝔼 V, Letters.maximum t s r V) ≤ (867 / 1000) / 2 ^ 5449 := by
  simp only [Letters.maximum, Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun p _ => Pair.mean_cost s t r true p).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  norm_num

theorem bad_tight (t : Twiddles) (s : Setup stock) (r : RowWords) :
    (𝔼 V, flag (¬ coolTight s t r V)) ≤ 228 / 2 ^ 40 := by
  have he (V) : flag (¬ coolTight s t r V) * (1 / 2 ^ 5417) ≤ Letters.maximum t s r V := by
    by_cases h : coolTight s t r V
    · rw [flag_false (not_not.mpr h), zero_mul]
      exact Finset.sum_nonneg fun _ _ => Pair.nonneg _ _ _ _ _ _
    rw [flag_true h, one_mul]
    exact le_of_not_ge h
  have hu := (Finset.expect_le_expect (s := Finset.univ) fun V _ => he V).trans
    (mean_tight t s r)
  rw [← Finset.expect_mul] at hu
  exact (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < 1 / 2 ^ 5417)).mp
    (hu.trans (by norm_num))

theorem regular_tight (k : Response.Fixed) (t : Twiddles)
    (h : coolTight (secret k.1) t k.2.2 k.2.1) :
    PhaseSum.regular (Letters.sample k t) Letters.encode (1 / 2 ^ 5417) := by
  intro p
  refine (Letters.energy k t p).trans ?_
  exact (Finset.single_le_sum (f := fun q => Pair.cost (secret k.1) t k.2.2 true q k.2.1)
    (fun _ _ => Pair.nonneg _ _ _ _ _ _) (Finset.mem_univ p)).trans h

theorem rare_tight (rows : RowLaws stock) (t : Twiddles) (n : ℕ) :
    Hybrid.mean rows (fun a : Hybrid.Base n =>
      flag (¬ coolTight (secret a.1.1) t a.1.2.2 a.1.2.1)) ≤ 228 / 2 ^ 40 :=
  Sparse.fixed rows (fun a V b => flag (¬ coolTight (secret a) t b V))
    fun a b => bad_tight t (secret a) b

/-- Weighted-AM-GM + tightened `1/2^5417` fixed-vector bound on `OrderMix`. -/
theorem fixed_weighted (k : Response.Fixed) (t : Twiddles) (f : Hybrid.Registers)
    (bs : List Op) {r MV MW : ℕ} (hV : 0 < MV) (hW : 0 < MW)
    (V W : Fin r → Z)
    (h : coolTight (secret k.1) t k.2.2 k.2.1)
    (hb : ∀ o ∈ bs, o = ((0, 0) : Op))
    (q : Tuple bs.length) (hr : 0 < r)
    (hl : (List.ofFn V ++ List.ofFn W).Subperm (List.ofFn q).tail)
    (hv : fibres (letter ∘ V) MV) (hw : fibres (letter ∘ W) MW) :
    (𝔼 u, flag (q ∈ Harmonic.residual (requests (Sparse.issued t k f bs u)))) ≤
      ((1 / 2 ^ 5417 : ℝ) * Fintype.card Z) ^ r *
        Real.sqrt (((MV ^ 2758 : ℕ) : ℝ) * ((MW ^ 2758 : ℕ) : ℝ)) := by
  cases bs with
  | nil =>
    have he := hl.length_le
    simp only [List.length_append, List.length_ofFn, List.length_tail, List.length_nil] at he
    omega
  | cons o bs =>
    obtain ⟨rfl, ht⟩ := List.forall_mem_cons.mp hb
    refine le_trans (b := 𝔼 u, flag (0 + Letters.total (Sparse.issued t k f ((0, 0) :: bs) u) q = 0)) ?_ ?_
    · exact Finset.expect_le_expect fun u _ => monoFlag fun hi =>
        (zero_add _).trans (Letters.vanish _ _ hi)
    rw [Letters.law k t f bs ht, tracks (n := bs.length)]
    rw [List.ofFn_succ, List.tail_cons] at hl
    have hV' : 0 < MV ^ 2758 := pow_pos hV _
    have hW' : 0 < MW ^ 2758 := pow_pos hW _
    have hbd := bound_weighted (Letters.sample k t) (Letters.state k) Letters.encode
      (regular_tight k t h) (by positivity) (fun a => parallel (ι := Site) (letter a))
      _ hV' hW' V W hl
      (ShuffleSum.product (ι := Site) _ hv)
      (ShuffleSum.product (ι := Site) _ hw)
      (Letters.state k (Hybrid.query f (0, 0)))
      (0 + Letters.row (q 0) (Hybrid.query f (0, 0))) 0
    exact hbd

theorem fixed_tight (k : Response.Fixed) (t : Twiddles) (f : Hybrid.Registers)
    (bs : List Op) {r M : ℕ} (V W : Fin r → Z)
    (h : coolTight (secret k.1) t k.2.2 k.2.1)
    (hb : ∀ o ∈ bs, o = ((0, 0) : Op))
    (q : Tuple bs.length) (hr : 0 < r)
    (hl : (List.ofFn V ++ List.ofFn W).Subperm (List.ofFn q).tail)
    (hv : fibres (letter ∘ V) M) (hw : fibres (letter ∘ W) M) :
    (𝔼 u, flag (q ∈ Harmonic.residual (requests (Sparse.issued t k f bs u)))) ≤
      PhaseSum.cost (1 / 2 ^ 5417) (Fintype.card Z) r (M ^ 2758) := by
  cases bs with
  | nil =>
    have he := hl.length_le
    simp only [List.length_append, List.length_ofFn, List.length_tail, List.length_nil] at he
    omega
  | cons o bs =>
    obtain ⟨rfl, ht⟩ := List.forall_mem_cons.mp hb
    refine le_trans (b := 𝔼 u, flag (0 + Letters.total (Sparse.issued t k f ((0, 0) :: bs) u) q = 0)) ?_ ?_
    · exact Finset.expect_le_expect fun u _ => monoFlag fun hi =>
        (zero_add _).trans (Letters.vanish _ _ hi)
    rw [Letters.law k t f bs ht, tracks (n := bs.length)]
    rw [List.ofFn_succ, List.tail_cons] at hl
    exact OrderMix.bound (Letters.sample k t) (Letters.state k) Letters.encode
      (regular_tight k t h) (by positivity) (fun a => parallel (ι := Site) (letter a))
      _ V W hl (ShuffleSum.product (ι := Site) _ hv) (ShuffleSum.product (ι := Site) _ hw) _ _ _

/-- Tightened `QuarterMix` block bit budgets at `5401` bits/step (up from `5399`). -/
def blockBitsTight : QuarterMix.Block → ℕ
  | .single _ => 4699
  | .pair10 _ => 9619
  | .pair19 _ => 9812

def planBitsTight : List QuarterMix.Block → ℕ
  | [] => 0
  | b :: bs => blockBitsTight b + planBitsTight bs

theorem rangePlan19_bitsTight (d : ℕ) :
    planBitsTight (QuarterMix.rangePlan19 d) = (d / 2) * 9812 + (d % 2) * 4699 := by
  induction d using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more d ih0 _ =>
    simp only [QuarterMix.rangePlan19, planBitsTight, blockBitsTight, ih0]
    omega

theorem block_nat_le_tight (b : QuarterMix.Block) :
    b.cap ^ 2758 * 2 ^ (blockBitsTight b) ≤ 2 ^ (5401 * b.steps) := by
  cases b with
  | single _ => exact (by decide +kernel : 272 ^ 2758 * 2 ^ 4699 ≤ 2 ^ (5401 * 5))
  | pair10 _ => exact (by decide +kernel : 18016 ^ 2758 * 2 ^ 9619 ≤ 2 ^ (5401 * 9))
  | pair19 _ => exact (by decide +kernel : 4416 ^ 2758 * 2 ^ 9812 ≤ 2 ^ (5401 * 8))

theorem plan_nat_le_tight (ps : List QuarterMix.Block) :
    (QuarterMix.planCap ps) ^ 2758 * 2 ^ (planBitsTight ps) ≤
      2 ^ (5401 * QuarterMix.planSteps ps) := by
  induction ps with
  | nil => simp [QuarterMix.planCap, planBitsTight, QuarterMix.planSteps]
  | cons b bs ih =>
    simp only [QuarterMix.planCap, planBitsTight, QuarterMix.planSteps,
      Nat.mul_pow, pow_add, Nat.mul_add]
    calc
      b.cap ^ 2758 * (QuarterMix.planCap bs) ^ 2758 * (2 ^ blockBitsTight b * 2 ^ planBitsTight bs)
          = (b.cap ^ 2758 * 2 ^ blockBitsTight b) *
            ((QuarterMix.planCap bs) ^ 2758 * 2 ^ planBitsTight bs) := by ring
      _ ≤ 2 ^ (5401 * b.steps) * 2 ^ (5401 * QuarterMix.planSteps bs) :=
          Nat.mul_le_mul (block_nat_le_tight b) ih

theorem cost_of_nat_le_tight {r M B : ℕ} (h : M ^ 2758 * 2 ^ B ≤ 2 ^ (5401 * r)) :
    PhaseSum.cost (1 / 2 ^ 5417) (Fintype.card Z) r (M ^ 2758) ≤ 1 / 2 ^ B := by
  have hcard : (1 / 2 ^ 5417 : ℝ) * (Fintype.card Z : ℝ) = 1 / 2 ^ 5401 := by
    rw [Fintype.card_fin]
    norm_num
  unfold PhaseSum.cost
  rw [hcard, div_pow, one_pow, ← pow_mul, one_div_mul_eq_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem plan_cost_tight (ps : List QuarterMix.Block) :
    PhaseSum.cost (1 / 2 ^ 5417) (Fintype.card Z) (QuarterMix.planSteps ps)
      ((QuarterMix.planCap ps) ^ 2758) ≤ 1 / 2 ^ (planBitsTight ps) :=
  cost_of_nat_le_tight (plan_nat_le_tight ps)

theorem fixed_of_plan_tight (k : Response.Fixed) (t : Twiddles) (f : Hybrid.Registers)
    (bs : List Op) (h : coolTight (secret k.1) t k.2.2 k.2.1)
    (hb : ∀ o ∈ bs, o = ((0, 0) : Op))
    (q : Tuple bs.length) (ps : List QuarterMix.Block) (hne : ps ≠ [])
    (hv : QuarterMix.planValid ps)
    (hr : ∀ b ∈ ps, b.ready (List.ofFn q).tail) :
    (𝔼 u, flag (q ∈ Harmonic.residual (requests (Sparse.issued t k f bs u)))) ≤
      1 / 2 ^ (planBitsTight ps) := by
  obtain ⟨U, V, hu, hv', hp⟩ := QuarterMix.select (List.ofFn q).tail ps hv hr
  obtain ⟨A, rfl⟩ := OrderMix.witness U hu.1
  obtain ⟨B, rfl⟩ := OrderMix.witness V hv'.1
  exact (fixed_tight k t f bs A B h hb q (QuarterMix.planSteps_pos hne) hp
    (OrderMix.bounded A hu.2.2) (OrderMix.bounded B hv'.2.2)).trans (plan_cost_tight ps)

end TightTape

end Circuit.OrderMixWeighted
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

module
public import FormalProof4FHE.TFHE.PBSPostLowWeights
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
open Sparse (issued)

set_option exponentiation.threshold 20000

def found2 {n : ℕ} (cs : Fin n → Cipher) : Prop :=
  OrderBand.hit cs (spell 2 (by decide)) (fun b => share1 (1223 / 1000) (spell 2 (by decide) b))

def found3 {n : ℕ} (cs : Fin n → Cipher) : Prop :=
  OrderBand.hit cs (spell 3 (by decide)) (fun b => share1 (409 / 250) (spell 3 (by decide) b))

def found4 {n : ℕ} (cs : Fin n → Cipher) : Prop :=
  OrderBand.hit cs (spell 4 (by decide)) (fun b => share1 (1313 / 500) (spell 4 (by decide) b))

def found5 {n : ℕ} (cs : Fin n → Cipher) : Prop :=
  OrderBand.hit cs (spell 5 (by decide)) (fun b => share2 (1829 / 1000) (spell 5 (by decide) b))

def menu4 (n : ℕ) : Finset (Tuple n) := if n ≤ 6100 then rawPool4 n else ∅
def menu5B (n : ℕ) : Finset (Tuple n) := if n ≤ 5837 then rawPool5B n else ∅
def menu5C (n : ℕ) : Finset (Tuple n) := if n ≤ 5837 then rawPool5C n else ∅

def hitPool {n : ℕ} (cs : Fin n → Cipher) (M : Finset (Tuple n)) (B : ℕ) : Prop :=
  OrderBand.hit cs (fun p : { q // q ∈ M } => p.val) (fun _ => 1 / 2 ^ B)

def foundLow {n : ℕ} (cs : Fin n → Cipher) : Prop :=
  found2 cs ∨ found3 cs ∨ found4 cs ∨ found5 cs ∨
    hitPool cs (menu4 n) 12762 ∨ hitPool cs (menu5B n) 16623 ∨ hitPool cs (menu5C n) 12695

section Batch
variable (k : Response.Fixed) (t : Twiddles) (f : Hybrid.Registers) (bs : List Op)
local notation "σ" => secret (Prod.fst k)
local notation "R" => Prod.fst (Prod.snd k)
local notation "T" => Prod.snd (Prod.snd k)
local notation "OK" => Greedy.cool σ t T R
local notation "op" => ((0, 0) : Op)
local notation "G" => bs.length
local notation "J" => issued t k f bs

theorem hitPool_bound (h : OK) (hb : ∀ o ∈ bs, o = op)
    (M : Finset (Tuple G)) (B : ℕ) :
    (𝔼 u, flag (hitPool (J u) M B)) ≤ (M.card : ℝ) * (1 / 2 ^ B) := by
  have hh := OrderBand.any_list k t f bs h hb
    (fun p : { q // q ∈ M } => p.val) (fun _ => (1 / 2 ^ B : ℝ)) (fun _ => by positivity)
  refine hh.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

theorem batch (h : OK) (hb : ∀ o ∈ bs, o = op) :
    (𝔼 u, flag (foundLow (J u))) ≤ 5 / 2 ^ 56 := by
  have h2 : (𝔼 u, flag (found2 (J u))) ≤ 1 / 2 ^ 56 :=
    (OrderBand.any_list k t f bs h hb _ _ (fun _ => share1_nonneg (by norm_num) _)).trans
      (sum_share1 2 G (by decide) (1223 / 1000) (by norm_num) sum_inv1_d2)
  have h3 : (𝔼 u, flag (found3 (J u))) ≤ 1 / 2 ^ 56 :=
    (OrderBand.any_list k t f bs h hb _ _ (fun _ => share1_nonneg (by norm_num) _)).trans
      (sum_share1 3 G (by decide) (409 / 250) (by norm_num) sum_inv1_d3)
  have h4 : (𝔼 u, flag (found4 (J u))) ≤ 1 / 2 ^ 56 :=
    (OrderBand.any_list k t f bs h hb _ _ (fun _ => share1_nonneg (by norm_num) _)).trans
      (sum_share1 4 G (by decide) (1313 / 500) (by norm_num) sum_inv1_d4)
  have h5 : (𝔼 u, flag (found5 (J u))) ≤ 1 / 2 ^ 56 :=
    (OrderBand.any_list k t f bs h hb _ _ (fun _ => share2_nonneg (by norm_num) _)).trans
      (sum_share2 5 G (by decide) (1829 / 1000) (by norm_num) sum_inv2_d5)
  have hm4 : (𝔼 u, flag (hitPool (J u) (menu4 G) 12762)) ≤ 1 / 2 ^ 218 := by
    refine (hitPool_bound k t f bs h hb (menu4 G) 12762).trans ?_
    unfold menu4
    by_cases hG : G ≤ 6100
    · simp only [hG, ↓reduceIte]
      have hc : ((rawPool4 G).card : ℝ) ≤ (2 : ℝ) ^ 12544 := by exact_mod_cast rawPool4_card hG
      refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    · simp only [hG, ↓reduceIte, Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity
  have hm5B : (𝔼 u, flag (hitPool (J u) (menu5B G) 16623)) ≤ 1 / 2 ^ 1173 := by
    refine (hitPool_bound k t f bs h hb (menu5B G) 16623).trans ?_
    unfold menu5B
    by_cases hG : G ≤ 5837
    · simp only [hG, ↓reduceIte]
      have hc : ((rawPool5B G).card : ℝ) ≤ (2 : ℝ) ^ 15450 := by exact_mod_cast rawPool5B_card hG
      refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    · simp only [hG, ↓reduceIte, Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity
  have hm5C : (𝔼 u, flag (hitPool (J u) (menu5C G) 12695)) ≤ 1 / 2 ^ 333 := by
    refine (hitPool_bound k t f bs h hb (menu5C G) 12695).trans ?_
    unfold menu5C
    by_cases hG : G ≤ 5837
    · simp only [hG, ↓reduceIte]
      have hc : ((rawPool5C G).card : ℝ) ≤ (2 : ℝ) ^ 12362 := by exact_mod_cast rawPool5C_card hG
      refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    · simp only [hG, ↓reduceIte, Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity
  have h1 : (𝔼 u, flag (foundLow (J u))) ≤
      (𝔼 u, flag (found2 (J u))) + (𝔼 u, flag (found3 (J u))) +
      (𝔼 u, flag (found4 (J u))) + (𝔼 u, flag (found5 (J u))) +
      (𝔼 u, flag (hitPool (J u) (menu4 G) 12762)) +
      (𝔼 u, flag (hitPool (J u) (menu5B G) 16623)) +
      (𝔼 u, flag (hitPool (J u) (menu5C G) 12695)) := by
    simp only [← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun u _ => ?_
    unfold foundLow
    have hu := fun {p q : Prop} => flag_union (p := p ∨ q) (q := p) (r := q) id
    calc flag (found2 (J u) ∨ found3 (J u) ∨ found4 (J u) ∨ found5 (J u) ∨
            hitPool (J u) (menu4 G) 12762 ∨ hitPool (J u) (menu5B G) 16623 ∨
            hitPool (J u) (menu5C G) 12695)
        ≤ flag (found2 (J u)) + flag (found3 (J u) ∨ found4 (J u) ∨ found5 (J u) ∨
            hitPool (J u) (menu4 G) 12762 ∨ hitPool (J u) (menu5B G) 16623 ∨
            hitPool (J u) (menu5C G) 12695) := hu
      _ ≤ flag (found2 (J u)) + (flag (found3 (J u)) + flag (found4 (J u) ∨ found5 (J u) ∨
            hitPool (J u) (menu4 G) 12762 ∨ hitPool (J u) (menu5B G) 16623 ∨
            hitPool (J u) (menu5C G) 12695)) := add_le_add le_rfl hu
      _ ≤ flag (found2 (J u)) + (flag (found3 (J u)) + (flag (found4 (J u)) +
            flag (found5 (J u) ∨ hitPool (J u) (menu4 G) 12762 ∨
              hitPool (J u) (menu5B G) 16623 ∨ hitPool (J u) (menu5C G) 12695))) :=
          add_le_add le_rfl (add_le_add le_rfl hu)
      _ ≤ flag (found2 (J u)) + (flag (found3 (J u)) + (flag (found4 (J u)) +
            (flag (found5 (J u)) + flag (hitPool (J u) (menu4 G) 12762 ∨
              hitPool (J u) (menu5B G) 16623 ∨ hitPool (J u) (menu5C G) 12695)))) :=
          add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl hu))
      _ ≤ flag (found2 (J u)) + (flag (found3 (J u)) + (flag (found4 (J u)) +
            (flag (found5 (J u)) + (flag (hitPool (J u) (menu4 G) 12762) +
              flag (hitPool (J u) (menu5B G) 16623 ∨ hitPool (J u) (menu5C G) 12695))))) :=
          add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl hu)))
      _ ≤ flag (found2 (J u)) + (flag (found3 (J u)) + (flag (found4 (J u)) +
            (flag (found5 (J u)) + (flag (hitPool (J u) (menu4 G) 12762) +
              (flag (hitPool (J u) (menu5B G) 16623) +
                flag (hitPool (J u) (menu5C G) 12695)))))) :=
          add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
            (add_le_add le_rfl (add_le_add le_rfl hu))))
      _ = _ := by ring
  have htiny1 : (1 / 2 ^ 218 : ℝ) ≤ 1 / 2 ^ 58 :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 58 ≤ 218))
  have htiny2 : (1 / 2 ^ 1173 : ℝ) ≤ 1 / 2 ^ 58 :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 58 ≤ 1173))
  have htiny3 : (1 / 2 ^ 333 : ℝ) ≤ 1 / 2 ^ 58 :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 58 ≤ 333))
  linarith only [h1, h2, h3, h4, h5, hm4, hm5B, hm5C, htiny1, htiny2, htiny3]

def lowStop {v : ℕ} (cs : Fin v → Cipher) : Prop :=
  PostRank.lowStop cs ∨ foundLow cs

theorem both (hn : G ≤ 2 ^ 40) (hg : 5325 ≤ G) (hl : Fiber.linked bs.reverse)
    (hb : ∀ o ∈ bs, o = op) :
    (𝔼 u, flag (lowStop (J u))) ≤
      flag (¬ OK) + (1 / 2 ^ 39 + 1 / 2 ^ 45 + 15 / 2 ^ 56) := by
  by_cases h : OK
  · have hu := PostRank.both k t f bs hn hg hl hb
    rw [flag_false (not_not.mpr h), zero_add] at hu ⊢
    refine (le_trans ?_ (add_le_add hu (batch k t f bs h hb))).trans_eq (by ring)
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun _ _ => flag_union id
  rw [flag_true h]
  refine Finset.expect_le Finset.univ_nonempty fun _ _ => ?_
  unfold flag
  split <;> norm_num
end Batch

section Elimination

theorem sum_outside_le {d n : ℕ} (v : Fin n → C d) (good : C d → Bool) :
    (∑ j : Fin n, outsideFlag good (v j)) ≤ ((List.ofFn v).tail.filter good).length + 1 := by
  have hsum : ∀ {m : ℕ} (u : Fin m → C d),
      (∑ j : Fin m, outsideFlag good (u j)) = ((List.ofFn u).filter good).length := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro u
      rw [Fin.sum_univ_succ, List.ofFn_succ, List.filter_cons, ih]
      cases hg : good (u 0) <;> simp [outsideFlag, hg, Nat.add_comm]
  rw [hsum v]
  cases List.ofFn v with
  | nil => simp
  | cons x xs =>
    simp only [List.tail_cons, List.filter_cons]
    cases good x <;> simp

theorem passes_mono {n : ℕ} {q : Tuple n} {b1 b2 : ℝ}
    (h : OrderBand.passes q b1) (hle : b1 ≤ b2) : OrderBand.passes q b2 := by
  obtain ⟨r, M, V, W, hr, hl, hv, hw, hc⟩ := h
  exact ⟨r, M, V, W, hr, hl, hv, hw, hc.trans hle⟩

theorem elim_d2 {n : ℕ} (cs : Fin n → Cipher) (q : Tuple n)
    (hn : n ≤ 6780) (h : PostRank.remains cs)
    (hq : q ∈ TwoWeights.unpaid tuned cs)
    (hg : Quarter.grid 2 q) (hnot : ¬ Quarter.grid 1 q) :
    found2 cs := by
  have hres : q ∈ Harmonic.residual (requests cs) :=
    TwoWeights.subset tuned cs (Finset.mem_inter.mp hq).1
  have hsupp := PostRank.top_order_medium (d := 2) cs q h (by omega : n ≤ 8019) (by decide)
    (by decide) hres hnot
  obtain ⟨a, ha, hcnt⟩ := uniform_odd (d := 2) (K := 552) (by decide) (by decide) q hg
    (by omega)
  obtain ⟨v, hv⟩ := relative (d := 2) (by decide) q a ha hg
  have h1 := copies_one (by decide) q a v ha hv (by omega : 24 + 1 ≤ _)
  have hpass : OrderBand.passes q (1 / 2 ^ 9282) :=
    passes_of_unit (d := 2) (by decide) (by decide) _ q a v ha hv h1 bound_d2 d2_cost
  have hsh := share1_ge_of_fit (d := 2) (g := 6780) (B := 9282) (K := 1223 / 1000)
    (by decide) (by norm_num) cs q hn (fun hs => h.1 (.inl (.inl hs))) hq hg fit_d2
  refine ⟨fun j => Quarter.index 2 (q j), ?_, ?_⟩
  · dsimp only
    rw [spell_recover (by decide) q hg]
    exact passes_mono hpass hsh
  · rw [spell_recover (by decide) q hg]
    exact hres

theorem elim_d3 {n : ℕ} (cs : Fin n → Cipher) (q : Tuple n)
    (hn : n ≤ 6422) (h : PostRank.remains cs)
    (hq : q ∈ TwoWeights.unpaid tuned cs)
    (hg : Quarter.grid 3 q) (hnot : ¬ Quarter.grid 2 q) :
    found3 cs := by
  have hres : q ∈ Harmonic.residual (requests cs) :=
    TwoWeights.subset tuned cs (Finset.mem_inter.mp hq).1
  have hsupp := PostRank.top_order_medium (d := 3) cs q h (by omega : n ≤ 8019) (by decide)
    (by decide) hres hnot
  obtain ⟨a, ha, hcnt⟩ := uniform_odd (d := 3) (K := 276) (by decide) (by decide) q hg
    (by omega)
  obtain ⟨v, hv⟩ := relative (d := 3) (by decide) q a ha hg
  have h1 := copies_one (by decide) q a v ha hv (by omega : 46 + 1 ≤ _)
  have hpass : OrderBand.passes q (1 / 2 ^ 12092) :=
    passes_of_unit (d := 3) (by decide) (by decide) _ q a v ha hv h1 bound_d3 d3_cost
  have hsh := share1_ge_of_fit (d := 3) (g := 6422) (B := 12092) (K := 409 / 250)
    (by decide) (by norm_num) cs q hn (fun hs => h.1 (.inl (.inl hs))) hq hg fit_d3
  refine ⟨fun j => Quarter.index 3 (q j), ?_, ?_⟩
  · dsimp only
    rw [spell_recover (by decide) q hg]
    exact passes_mono hpass hsh
  · rw [spell_recover (by decide) q hg]
    exact hres

theorem elim_d4 {n : ℕ} (cs : Fin n → Cipher) (q : Tuple n)
    (hn : n ≤ 6100) (h : PostRank.remains cs)
    (hq : q ∈ TwoWeights.unpaid tuned cs)
    (hg : Quarter.grid 4 q) (hnot : ¬ Quarter.grid 3 q) :
    found4 cs ∨ hitPool cs (menu4 n) 12762 := by
  have hres : q ∈ Harmonic.residual (requests cs) :=
    TwoWeights.subset tuned cs (Finset.mem_inter.mp hq).1
  have hsupp := PostRank.top_order_medium (d := 4) cs q h (by omega : n ≤ 8019) (by decide)
    (by decide) hres hnot
  obtain ⟨a, ha, hcnt⟩ := uniform_odd (d := 4) (K := 138) (by decide) (by decide) q hg
    (by omega)
  obtain ⟨v, hv⟩ := relative (d := 4) (by decide) q a ha hg
  let p : C 4 → Bool := fun x => !isBad4 x
  by_cases h32 : 32 ≤ ((List.ofFn v).tail.filter p).length
  · left
    have h1 := copies_one (by decide) q a v ha hv (by omega : 16 + 1 ≤ _)
    have hpass : OrderBand.passes q (1 / 2 ^ 16617) :=
      passes_of_good_filter (d := 4) (g1 := 4) (by decide) _ q a v p (by decide) ha hv h1 h32
        (fun x hx => bound_d4_pair x (by simpa [p] using hx)) d4_pair_cost
    have hsh := share1_ge_of_fit (d := 4) (g := 6253) (B := 16617) (K := 1313 / 500)
      (by decide) (by norm_num) cs q (by omega) (fun hs => h.1 (.inl (.inl hs))) hq hg fit_d4
    refine ⟨fun j => Quarter.index 4 (q j), ?_, ?_⟩
    · dsimp only
      rw [spell_recover (by decide) q hg]
      exact passes_mono hpass hsh
    · rw [spell_recover (by decide) q hg]
      exact hres
  · right
    have h1 := copies_one (by decide) q a v ha hv (by omega : 68 + 1 ≤ _)
    have hpass : OrderBand.passes q (1 / 2 ^ 12762) :=
      passes_of_unit (d := 4) (by decide) (by decide) _ q a v ha hv h1 bound_d4_unit d4_unit_cost
    have hout : (∑ j : Fin n, outsideFlag p (v j)) ≤ 32 := by
      have hh := sum_outside_le v p
      omega
    have hmem : q ∈ menu4 n := by
      simp only [menu4, hn, ↓reduceIte]
      refine Finset.mem_image.mpr ⟨(a, v), ?_, funext fun j => (hv j).symm⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_univ a,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hout⟩⟩
    exact ⟨⟨q, hmem⟩, hpass, hres⟩

theorem elim_d5 {n : ℕ} (cs : Fin n → Cipher) (q : Tuple n)
    (hn : n ≤ 5837) (h : PostRank.remains cs)
    (hq : q ∈ TwoWeights.unpaid tuned cs)
    (hg : Quarter.grid 5 q) (hnot : ¬ Quarter.grid 4 q) :
    found5 cs ∨ hitPool cs (menu5B n) 16623 ∨ hitPool cs (menu5C n) 12695 := by
  have hres : q ∈ Harmonic.residual (requests cs) :=
    TwoWeights.subset tuned cs (Finset.mem_inter.mp hq).1
  have hsupp := PostRank.top_order_medium (d := 5) cs q h (by omega : n ≤ 8019) (by decide)
    (by decide) hres hnot
  obtain ⟨a, ha, hcnt⟩ := uniform_odd (d := 5) (K := 69) (by decide) (by decide) q hg
    (by omega)
  obtain ⟨v, hv⟩ := relative (d := 5) (by decide) q a ha hg
  let p5 : C 5 → Bool := fun x => !isBad5 x
  by_cases h32 : 32 ≤ ((List.ofFn v).tail.filter p5).length
  · left
    have h1 := copies_one (by decide) q a v ha hv (by omega : 24 + 1 ≤ _)
    have hpass : OrderBand.passes q (1 / 2 ^ 18139) :=
      passes_of_good_filter (d := 5) (g1 := 6) (by decide) _ q a v p5 (by decide) ha hv h1 h32
        (fun x hx => bound_d5_pair x (by simpa [p5] using hx)) d5_pair_cost
    have hsh := share2_ge_of_fit (d := 5) (g := 5837) (B := 18139) (K := 1829 / 1000)
      (by decide) (by norm_num) cs q hn (fun hs => h.1 (.inl (.inl hs))) hq hg fit_d5
    refine ⟨fun j => Quarter.index 5 (q j), ?_, ?_⟩
    · dsimp only
      rw [spell_recover (by decide) q hg]
      exact passes_mono hpass hsh
    · rw [spell_recover (by decide) q hg]
      exact hres
  · right
    by_cases htwo : 32 ≤ ((List.ofFn v).tail.filter isTwo5).length
    · left
      have h1 := copies_one (by decide) q a v ha hv (by omega : 24 + 1 ≤ _)
      have hpass : OrderBand.passes q (1 / 2 ^ 16623) :=
        passes_of_good_filter (d := 5) (g1 := 6) (by decide) _ q a v isTwo5 (by decide) ha hv
          h1 htwo bound_d5_two d5_two_cost
      have hout : (∑ j : Fin n, outsideFlag p5 (v j)) ≤ 32 := by
        have hh := sum_outside_le v p5
        omega
      have hmem : q ∈ menu5B n := by
        simp only [menu5B, hn, ↓reduceIte]
        refine Finset.mem_image.mpr ⟨(a, v), ?_, funext fun j => (hv j).symm⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_univ a,
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hout⟩⟩
      exact ⟨⟨q, hmem⟩, hpass, hres⟩
    · right
      have h1 := copies_one (by decide) q a v ha hv (by omega : 64 + 1 ≤ _)
      have hpass : OrderBand.passes q (1 / 2 ^ 12695) :=
        passes_of_unit (d := 5) (r := 32) (by decide) (by decide) _ q a v ha hv h1
          (fun z => replicate_collision 16 z bound_d5_unit) d5_unit_cost
      have hcore_le : ((List.ofFn v).tail.filter (fun x => !isBad5Core x)).length ≤
          ((List.ofFn v).tail.filter p5).length + ((List.ofFn v).tail.filter isTwo5).length := by
        have hgen : ∀ L : List (C 5),
            (L.filter (fun x => !isBad5Core x)).length ≤
              (L.filter p5).length + (L.filter isTwo5).length := by
          intro L
          induction L with
          | nil => simp
          | cons x xs ih =>
            simp only [List.filter_cons]
            have hpt : ∀ c : C 5,
                (if !isBad5Core c then 1 else 0) ≤
                  (if p5 c then 1 else 0) + (if isTwo5 c then 1 else 0) := by
              intro c
              by_cases hc : isBad5Core c = true <;> by_cases ht : isTwo5 c = true <;>
                simp [p5, isBad5, hc, ht]
            have hx := hpt x
            cases hc : !isBad5Core x <;> cases hp : p5 x <;> cases ht : isTwo5 x <;>
              simp [hc, hp, ht] at hx ⊢ <;> omega
        exact hgen _
      have hout : (∑ j : Fin n, outsideFlag (fun x => !isBad5Core x) (v j)) ≤ 63 := by
        have hh := sum_outside_le v (fun x => !isBad5Core x)
        omega
      have hmem : q ∈ menu5C n := by
        simp only [menu5C, hn, ↓reduceIte]
        refine Finset.mem_image.mpr ⟨(a, v), ?_, funext fun j => (hv j).symm⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_univ a,
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hout⟩⟩
      exact ⟨⟨q, hmem⟩, hpass, hres⟩

end Elimination
end Circuit.PostLow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

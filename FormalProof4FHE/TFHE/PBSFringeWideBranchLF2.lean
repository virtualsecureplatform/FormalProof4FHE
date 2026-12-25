module
public import FormalProof4FHE.TFHE.PBSFringeWideBranchLF
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 8192

namespace Circuit.FringeWide
open Double Triple.Dormant Fiber Smooth Rectangle Exposure

/-!
# Legendre-Fenchel bounds for Cases 3, `r = 3`, Case 4 (`L^4` `Sym^4`), and Hockey-Stick LF sum

Proves:
1. `branch_case3` (`r = 1 + loop`, `B = 4/5`, `mass = 1285/1024`, `Cstep = 120/100`).
2. `branch_r3` (`r = 3`, no loop, `B = 4/5`, `mass = 1285/1024`, `Cstep = 135/100`).
3. `branch_case4` (`r = 2`, no loop, `B = qrt (1/2)`, seamless `L^4` `Sym^4`, `235/100`, `blur_cs_double`).
4. Hockey-Stick telescoping LF graph sum (`lf_total_le`): for all `35 ≤ e` with `b + 8 * e ≤ 3368`,
   the sum of all 5 LF categories across any graph `s` (`s.card < b`) is `≤ 4 * (1 / 2^e)`.
-/

/-! ## Section 1: Multi-digit Walsh matrix-product identities and kernel cert decoders -/

private theorem chi_fin7_prod (ξ : Fin 7 × Bool → ZMod 2) (f : Fin 7 → Bool → ZMod 2) :
    chi ξ (fun p => f p.1 p.2) = ∏ r : Fin 7, chi (fun b => ξ (r, b)) (f r) := by
  have hsign_add : ∀ a b : ZMod 2,
      (if a + b = 0 then (1 : ℝ) else -1) = (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
    intro a b
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
      have hv := ZMod.val_lt x
      interval_cases h : x.val
      · left; exact (ZMod.val_eq_zero _).mp h
      · right; rw [← ZMod.natCast_zmod_val x, h]; rfl
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
    · simp
    · simp [h10]
    · simp [h10]
    · simp [h10, h11]
  have hdot : dot ξ (fun p => f p.1 p.2) = ∑ r : Fin 7, dot (fun b => ξ (r, b)) (f r) := by
    unfold dot; exact Fintype.sum_prod_type _
  have haux : ∀ (s : Finset (Fin 7)) (g : Fin 7 → ZMod 2),
      (if ∑ r ∈ s, g r = 0 then (1 : ℝ) else -1) = ∏ r ∈ s, (if g r = 0 then (1 : ℝ) else -1) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat iht =>
      rw [Finset.sum_insert hat, Finset.prod_insert hat, ← iht]
      exact hsign_add (g a) (∑ r ∈ t, g r)
  unfold chi; rw [hdot]; exact haux Finset.univ _

/-- Exact `k`-digit `T2` Walsh recurrence over `u ∈ Finset.range (4 ^ k)`. -/
private theorem word_T2_walsh_aux : ∀ (k : ℕ) (q : ℕ) (c0 : Fin 2) (ξ : Fin k → Bool → ZMod 2),
    (1 / (4 : ℝ) ^ k) * ∑ u ∈ Finset.range (4 ^ k),
      ∏ r : Fin k,
        chi (ξ r) (digTag ⟨(u / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ +
                   digTag ⟨((u + q + c0.val) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩) =
    if c0.val = 0 then (wordT2Vec k q (fun r => pack2 (ξ r))).1
    else (wordT2Vec k q (fun r => pack2 (ξ r))).2
  | 0, q, c0, ξ => by
    simp [wordT2Vec]
  | k + 1, q, c0, ξ => by
    have hpow : 0 < 4 ^ k := Nat.pow_pos (by decide)
    -- Split `u ∈ range (4^(k+1))` as `u = u0 + 4 * u'` with `u0 ∈ Fin 4, u' ∈ range (4^k)`
    let F : ℕ → ℝ := fun u =>
      ∏ r : Fin (k + 1),
        chi (ξ r) (digTag ⟨(u / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ +
                   digTag ⟨((u + q + c0.val) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩)
    have hsplit : ∑ u ∈ Finset.range (4 ^ (k + 1)), F u =
        ∑ u0 : Fin 4, ∑ u' ∈ Finset.range (4 ^ k), F (u0.val + 4 * u') := by
      have hbij : Finset.range (4 ^ (k + 1)) =
          (Finset.univ ×ˢ Finset.range (4 ^ k) : Finset (Fin 4 × ℕ)).image (fun p => p.1.val + 4 * p.2) := by
        ext u
        simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
        constructor
        · intro hu
          refine ⟨(⟨u % 4, Nat.mod_lt _ (by decide)⟩, u / 4), ?_, by dsimp only; omega⟩
          rw [pow_succ'] at hu; omega
        · rintro ⟨⟨u0, u'⟩, hu', rfl⟩
          have := u0.isLt; rw [pow_succ']; omega
      rw [hbij, Finset.sum_image (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by
        dsimp only at h
        have ha1 := a1.isLt; have ha2 := a2.isLt
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (by dsimp only; omega)), Finset.sum_product]
    have hF (u0 : Fin 4) (u' : ℕ) :
        F (u0.val + 4 * u') =
        chi (ξ 0) (digTag u0 + digTag ⟨(u0.val + q % 4 + c0.val) % 4, Nat.mod_lt _ (by decide)⟩) *
        ∏ r : Fin k,
          chi (ξ r.succ)
            (digTag ⟨(u' / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ +
             digTag ⟨((u' + q / 4 + (u0.val + q % 4 + c0.val) / 4) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩) := by
      unfold F
      rw [Fin.prod_univ_succ]
      congr 1
      · have hu0 := u0.isLt
        have h1 : ⟨((u0.val + 4 * u') / 4 ^ 0) % 4, Nat.mod_lt _ (by decide)⟩ = u0 :=
          Fin.ext (by simp only [pow_zero, Nat.div_one]; omega)
        have h2 : ((u0.val + 4 * u' + q + c0.val) / 4 ^ 0) % 4 = (u0.val + q % 4 + c0.val) % 4 := by
          simp only [pow_zero, Nat.div_one]; omega
        simp only [Fin.val_zero, h1, h2]
      · refine Finset.prod_congr rfl fun r _ => ?_
        have hu0 := u0.isLt
        have h1 : ((u0.val + 4 * u') / 4 ^ (r.val + 1)) % 4 = (u' / 4 ^ r.val) % 4 := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul, show (u0.val + 4 * u') / 4 = u' by omega]
        have h2 : ((u0.val + 4 * u' + q + c0.val) / 4 ^ (r.val + 1)) % 4 =
            ((u' + q / 4 + (u0.val + q % 4 + c0.val) / 4) / 4 ^ r.val) % 4 := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul,
              show (u0.val + 4 * u' + q + c0.val) / 4 = u' + q / 4 + (u0.val + q % 4 + c0.val) / 4 by omega]
        simp only [Fin.val_succ, h1, h2]
    have hcarry (u0 : Fin 4) : (u0.val + q % 4 + c0.val) / 4 < 2 := by
      have := u0.isLt; have := c0.isLt; omega
    have hind (c1 : Fin 2) := word_T2_walsh_aux k (q / 4) c1 (fun r => ξ r.succ)
    have hsum_eq :
        (1 / (4 : ℝ) ^ (k + 1)) * ∑ u ∈ Finset.range (4 ^ (k + 1)), F u =
        ∑ c1 : Fin 2,
          ((T2Int (q % 4) (pack2 (ξ 0)).val c0.val c1.val : ℝ) / 4) *
          (if c1.val = 0 then (wordT2Vec k (q / 4) (fun r => pack2 (ξ r.succ))).1
           else (wordT2Vec k (q / 4) (fun r => pack2 (ξ r.succ))).2) := by
      rw [hsplit]
      have hterm : ∀ u0 : Fin 4,
          (∑ u' ∈ Finset.range (4 ^ k), F (u0.val + 4 * u')) =
          ∑ c1 : Fin 2, flag ((u0.val + q % 4 + c0.val) / 4 = c1.val) *
            chi (ξ 0) (digTag u0 + digTag ⟨(u0.val + q % 4 + c0.val) % 4, Nat.mod_lt _ (by decide)⟩) *
            ((4 : ℝ) ^ k * (if c1.val = 0 then (wordT2Vec k (q / 4) (fun r => pack2 (ξ r.succ))).1
              else (wordT2Vec k (q / 4) (fun r => pack2 (ξ r.succ))).2)) := by
        intro u0
        simp_rw [hF u0, ← Finset.mul_sum]
        set c : Fin 2 := ⟨(u0.val + q % 4 + c0.val) / 4, hcarry u0⟩
        have hih := hind c
        have hsum_c :
            ∑ u' ∈ Finset.range (4 ^ k),
              ∏ r : Fin k,
                chi (ξ r.succ)
                  (digTag ⟨(u' / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ +
                   digTag ⟨((u' + q / 4 + c.val) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩) =
            (4 : ℝ) ^ k * (if c.val = 0 then (wordT2Vec k (q / 4) (fun r => pack2 (ξ r.succ))).1
              else (wordT2Vec k (q / 4) (fun r => pack2 (ξ r.succ))).2) := by
          rw [← hih]; field_simp
        rw [Finset.sum_eq_single c]
        · rw [flag_true rfl, one_mul]; exact congrArg (_ * ·) hsum_c
        · intro c1 _ hc1
          have hne : (u0.val + q % 4 + c0.val) / 4 ≠ c1.val := fun h => hc1 (Fin.ext h.symm)
          rw [flag_false hne, zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ c) h
      simp_rw [hterm]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      have hT := T2_eq ⟨q % 4, Nat.mod_lt _ (by decide)⟩ (ξ 0) c0 c1
      simp only [← Finset.sum_mul, pow_succ']
      rw [hT]; field_simp
    rw [hsum_eq, Fin.sum_univ_two, wordT2Vec, t2Apply]
    have ht2 := t2Mat_eq
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at ht2
    obtain ⟨h00, h01, h10, h11⟩ := ht2 (q % 4) (Nat.mod_lt _ (by decide)) (pack2 (ξ 0)).val (pack2 (ξ 0)).isLt
    fin_cases c0 <;> simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    · rw [← h00, ← h01]; ring
    · rw [← h10, ← h11]; ring

private theorem sum_fin_eq_sum_range {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) = ∑ u ∈ Finset.range n, f ⟨u % n, Nat.mod_lt u hn⟩ := by
  rw [← Fin.sum_univ_eq_sum_range (fun u => f ⟨u % n, Nat.mod_lt u hn⟩)]
  refine Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext (Nat.mod_eq_of_lt i.isLt).symm)

theorem word_T2_walsh_eq (q : Fin 16384) (c0 : Fin 2) (ξ : Fin 7 × Bool → ZMod 2) :
    (𝔼 u : Fin 16384, chi ξ (fun p => wordTag u p.1 p.2 + wordTag (u + q + ⟨c0.val, by have := c0.isLt; omega⟩) p.1 p.2)) =
      if c0.val = 0 then (wordT2Vec 7 q.val (fun r => pack2 (fun b => ξ (r, b)))).1
      else (wordT2Vec 7 q.val (fun r => pack2 (fun b => ξ (r, b)))).2 := by
  have h1 := word_T2_walsh_aux 7 q.val c0 (fun r b => ξ (r, b))
  have hsum_fin := sum_fin_eq_sum_range (n := 16384) (by decide)
    (fun i : Fin 16384 => chi ξ (fun p => wordTag i p.1 p.2 + wordTag (i + q + ⟨c0.val, by have := c0.isLt; omega⟩) p.1 p.2))
  rw [← h1, Fintype.expect_eq_sum_div_card, Fintype.card_fin, one_div_mul_eq_div, hsum_fin]
  rw [show (4 : ℕ) ^ 7 = 16384 by decide, show (4 : ℝ) ^ 7 = 16384 by norm_num,
      show ((16384 : ℕ) : ℝ) = 16384 by norm_num]
  refine congrArg (· / (16384 : ℝ)) ?_
  refine Finset.sum_congr rfl fun u hu => ?_
  have hul : u < 16384 := Finset.mem_range.mp hu
  rw [chi_fin7_prod ξ (fun r b => wordTag ⟨u % 16384, Nat.mod_lt _ (by decide)⟩ r b +
    wordTag (⟨u % 16384, Nat.mod_lt _ (by decide)⟩ + q + ⟨c0.val, by have := c0.isLt; omega⟩) r b)]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h1' : (u % 16384 / 4 ^ r.val) % 4 = (u / 4 ^ r.val) % 4 := by rw [Nat.mod_eq_of_lt hul]
  have h2' : (((u % 16384 + q.val) % 16384 + c0.val) % 16384 / 4 ^ r.val) % 4 =
      ((u + q.val + c0.val) / 4 ^ r.val) % 4 := by
    have hpow : 4 ^ r.val * 4 ∣ 16384 := by
      have hr := r.isLt; interval_cases r.val <;> decide
    have hmod_eq : ((u % 16384 + q.val) % 16384 + c0.val) % 16384 = (u + q.val + c0.val) % 16384 := by
      rw [Nat.mod_eq_of_lt hul]; omega
    rw [hmod_eq]
    have hdv : ∀ n : ℕ, (n % 16384 / 4 ^ r.val) % 4 = (n / 4 ^ r.val) % 4 := fun n => by
      obtain ⟨m, hm⟩ := hpow
      have hpos : 0 < 4 ^ r.val := Nat.pow_pos (by decide)
      have hdiv : n = (n / 16384) * (4 ^ r.val * 4 * m) + n % 16384 := by
        rw [← hm, mul_comm]; exact (Nat.div_add_mod n 16384).symm
      have hq : n / 4 ^ r.val = 4 * ((n / 16384) * m) + (n % 16384) / 4 ^ r.val := by
        have hrew : (n / 16384) * (4 ^ r.val * 4 * m) = 4 ^ r.val * (4 * ((n / 16384) * m)) := by ring
        conv_lhs => rw [hdiv, hrew]
        rw [Nat.mul_add_div hpos]
      rw [hq, Nat.mul_add_mod]
    exact hdv (u + q.val + c0.val)
  simp only [wordTag, Fin.val_add, h1', h2']; rfl

/-- `k`-digit 4-state `M3` Walsh recurrence (`u + y + c1`, `2*u + c2`). -/
def wordM3Vec : (k : ℕ) → ℕ → (Fin k → Fin 4) → Fin 4 → ℝ
  | 0, _, _, _ => 1
  | k + 1, y, ξ, s0 =>
    ∑ s1 : Fin 4, ((M3Int (y % 4) (ξ 0).val s0.val s1.val : ℝ) / 4) *
      wordM3Vec k (y / 4) (fun r => ξ r.succ) s1

private theorem word_M3_walsh_aux : ∀ (k : ℕ) (y : ℕ) (s0 : Fin 4) (ξ : Fin k → Bool → ZMod 2),
    (1 / (4 : ℝ) ^ k) * ∑ u ∈ Finset.range (4 ^ k),
      ∏ r : Fin k,
        chi (ξ r) (digTag ⟨((u + y + s0.val / 2) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ +
                   digTag ⟨((2 * u + s0.val % 2) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩) =
    wordM3Vec k y (fun r => pack2 (ξ r)) s0
  | 0, _, _, _ => by simp [wordM3Vec]
  | k + 1, y, s0, ξ => by
    let F : ℕ → ℝ := fun u =>
      ∏ r : Fin (k + 1),
        chi (ξ r) (digTag ⟨((u + y + s0.val / 2) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ +
                   digTag ⟨((2 * u + s0.val % 2) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩)
    have hsplit : ∑ u ∈ Finset.range (4 ^ (k + 1)), F u =
        ∑ u0 : Fin 4, ∑ u' ∈ Finset.range (4 ^ k), F (u0.val + 4 * u') := by
      have hbij : Finset.range (4 ^ (k + 1)) =
          (Finset.univ ×ˢ Finset.range (4 ^ k) : Finset (Fin 4 × ℕ)).image (fun p => p.1.val + 4 * p.2) := by
        ext u
        simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
        constructor
        · intro hu
          refine ⟨(⟨u % 4, Nat.mod_lt _ (by decide)⟩, u / 4), ?_, by dsimp only; omega⟩
          rw [pow_succ'] at hu; omega
        · rintro ⟨⟨u0, u'⟩, hu', rfl⟩
          have := u0.isLt; rw [pow_succ']; omega
      rw [hbij, Finset.sum_image (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by
        dsimp only at h; have := a1.isLt; have := a2.isLt
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (by dsimp only; omega)), Finset.sum_product]
    have hnext (u0 : Fin 4) :
        ((u0.val + y % 4 + s0.val / 2) / 4) * 2 + (2 * u0.val + s0.val % 2) / 4 < 4 := by
      have := u0.isLt; have := s0.isLt; omega
    have hF (u0 : Fin 4) (u' : ℕ) :
        F (u0.val + 4 * u') =
        chi (ξ 0) (digTag ⟨(u0.val + y % 4 + s0.val / 2) % 4, Nat.mod_lt _ (by decide)⟩ +
                   digTag ⟨(2 * u0.val + s0.val % 2) % 4, Nat.mod_lt _ (by decide)⟩) *
        ∏ r : Fin k,
          let s1 : Fin 4 := ⟨((u0.val + y % 4 + s0.val / 2) / 4) * 2 + (2 * u0.val + s0.val % 2) / 4, hnext u0⟩
          chi (ξ r.succ)
            (digTag ⟨((u' + y / 4 + s1.val / 2) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ +
             digTag ⟨((2 * u' + s1.val % 2) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩) := by
      unfold F
      rw [Fin.prod_univ_succ]
      congr 1
      · have h1 : ((u0.val + 4 * u' + y + s0.val / 2) / 4 ^ 0) % 4 = (u0.val + y % 4 + s0.val / 2) % 4 := by
          simp only [pow_zero, Nat.div_one]; omega
        have h2 : ((2 * (u0.val + 4 * u') + s0.val % 2) / 4 ^ 0) % 4 = (2 * u0.val + s0.val % 2) % 4 := by
          simp only [pow_zero, Nat.div_one]; omega
        simp only [Fin.val_zero, h1, h2]
      · refine Finset.prod_congr rfl fun r _ => ?_
        have hu0 := u0.isLt; have hs0 := s0.isLt
        have h1 : ((u0.val + 4 * u' + y + s0.val / 2) / 4 ^ (r.val + 1)) % 4 =
            ((u' + y / 4 + (((u0.val + y % 4 + s0.val / 2) / 4) * 2 + (2 * u0.val + s0.val % 2) / 4) / 2) / 4 ^ r.val) % 4 := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          congr 2; omega
        have h2 : ((2 * (u0.val + 4 * u') + s0.val % 2) / 4 ^ (r.val + 1)) % 4 =
            ((2 * u' + (((u0.val + y % 4 + s0.val / 2) / 4) * 2 + (2 * u0.val + s0.val % 2) / 4) % 2) / 4 ^ r.val) % 4 := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          congr 2; omega
        simp only [Fin.val_succ, h1, h2]
    rw [hsplit]
    have hterm : ∀ u0 : Fin 4,
        (∑ u' ∈ Finset.range (4 ^ k), F (u0.val + 4 * u')) =
        ∑ s1 : Fin 4,
          flag (((u0.val + y % 4 + s0.val / 2) / 4) * 2 + (2 * u0.val + s0.val % 2) / 4 = s1.val) *
          chi (ξ 0) (digTag ⟨(u0.val + y % 4 + s0.val / 2) % 4, Nat.mod_lt _ (by decide)⟩ +
                     digTag ⟨(2 * u0.val + s0.val % 2) % 4, Nat.mod_lt _ (by decide)⟩) *
          ((4 : ℝ) ^ k * wordM3Vec k (y / 4) (fun r => pack2 (ξ r.succ)) s1) := by
      intro u0
      simp_rw [hF u0, ← Finset.mul_sum]
      set s1' : Fin 4 := ⟨((u0.val + y % 4 + s0.val / 2) / 4) * 2 + (2 * u0.val + s0.val % 2) / 4, hnext u0⟩
      have hih := word_M3_walsh_aux k (y / 4) s1' (fun r => ξ r.succ)
      have hsum_c :
          ∑ u' ∈ Finset.range (4 ^ k),
            ∏ r : Fin k,
              chi (ξ r.succ)
                (digTag ⟨((u' + y / 4 + s1'.val / 2) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ +
                 digTag ⟨((2 * u' + s1'.val % 2) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩) =
          (4 : ℝ) ^ k * wordM3Vec k (y / 4) (fun r => pack2 (ξ r.succ)) s1' := by
        rw [← hih]; field_simp
      rw [Finset.sum_eq_single s1']
      · rw [flag_true rfl, one_mul]; exact congrArg (_ * ·) hsum_c
      · intro s1 _ hs1
        have hne : ((u0.val + y % 4 + s0.val / 2) / 4) * 2 + (2 * u0.val + s0.val % 2) / 4 ≠ s1.val :=
          fun h => hs1 (Fin.ext h.symm)
        rw [flag_false hne, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ s1') h
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.mul_sum, wordM3Vec]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    have hM := M3_eq ⟨y % 4, Nat.mod_lt _ (by decide)⟩ (ξ 0) s0 s1
    simp only [← Finset.sum_mul, pow_succ']
    rw [hM]; field_simp

/-- `k`-digit 4-state `Mr3` Walsh recurrence (`u`, `u + q1 + c1`, `u + q2 + c2`). -/
def wordMr3Vec : (k : ℕ) → ℕ → ℕ → (Fin k → Fin 4) → Fin 4 → ℝ
  | 0, _, _, _, _ => 1
  | k + 1, q1, q2, ξ, s0 =>
    ∑ s1 : Fin 4, ((Mr3Int (q1 % 4) (q2 % 4) (ξ 0).val s0.val s1.val : ℝ) / 4) *
      wordMr3Vec k (q1 / 4) (q2 / 4) (fun r => ξ r.succ) s1

private theorem word_Mr3_walsh_aux : ∀ (k : ℕ) (q1 q2 : ℕ) (s0 : Fin 4) (ξ : Fin k → Bool → ZMod 2),
    (1 / (4 : ℝ) ^ k) * ∑ u ∈ Finset.range (4 ^ k),
      ∏ r : Fin k,
        chi (ξ r) (digTag ⟨(u / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ +
                   digTag ⟨((u + q1 + s0.val / 2) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ +
                   digTag ⟨((u + q2 + s0.val % 2) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩) =
    wordMr3Vec k q1 q2 (fun r => pack2 (ξ r)) s0
  | 0, _, _, _, _ => by simp [wordMr3Vec]
  | k + 1, q1, q2, s0, ξ => by
    let F : ℕ → ℝ := fun u =>
      ∏ r : Fin (k + 1),
        chi (ξ r) (digTag ⟨(u / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ +
                   digTag ⟨((u + q1 + s0.val / 2) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ +
                   digTag ⟨((u + q2 + s0.val % 2) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩)
    have hsplit : ∑ u ∈ Finset.range (4 ^ (k + 1)), F u =
        ∑ u0 : Fin 4, ∑ u' ∈ Finset.range (4 ^ k), F (u0.val + 4 * u') := by
      have hbij : Finset.range (4 ^ (k + 1)) =
          (Finset.univ ×ˢ Finset.range (4 ^ k) : Finset (Fin 4 × ℕ)).image (fun p => p.1.val + 4 * p.2) := by
        ext u
        simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
        constructor
        · intro hu
          refine ⟨(⟨u % 4, Nat.mod_lt _ (by decide)⟩, u / 4), ?_, by dsimp only; omega⟩
          rw [pow_succ'] at hu; omega
        · rintro ⟨⟨u0, u'⟩, hu', rfl⟩
          have := u0.isLt; rw [pow_succ']; omega
      rw [hbij, Finset.sum_image (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by
        dsimp only at h; have := a1.isLt; have := a2.isLt
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (by dsimp only; omega)), Finset.sum_product]
    have hnext (u0 : Fin 4) :
        ((u0.val + q1 % 4 + s0.val / 2) / 4) * 2 + (u0.val + q2 % 4 + s0.val % 2) / 4 < 4 := by
      have := u0.isLt; have := s0.isLt; omega
    have hF (u0 : Fin 4) (u' : ℕ) :
        F (u0.val + 4 * u') =
        chi (ξ 0) (digTag u0 +
                   digTag ⟨(u0.val + q1 % 4 + s0.val / 2) % 4, Nat.mod_lt _ (by decide)⟩ +
                   digTag ⟨(u0.val + q2 % 4 + s0.val % 2) % 4, Nat.mod_lt _ (by decide)⟩) *
        ∏ r : Fin k,
          let s1 : Fin 4 := ⟨((u0.val + q1 % 4 + s0.val / 2) / 4) * 2 + (u0.val + q2 % 4 + s0.val % 2) / 4, hnext u0⟩
          chi (ξ r.succ)
            (digTag ⟨(u' / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ +
             digTag ⟨((u' + q1 / 4 + s1.val / 2) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ +
             digTag ⟨((u' + q2 / 4 + s1.val % 2) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩) := by
      unfold F
      rw [Fin.prod_univ_succ]
      congr 1
      · have hu0 := u0.isLt
        have h0 : ⟨((u0.val + 4 * u') / 4 ^ 0) % 4, Nat.mod_lt _ (by decide)⟩ = u0 :=
          Fin.ext (by simp only [pow_zero, Nat.div_one]; omega)
        have h1 : ((u0.val + 4 * u' + q1 + s0.val / 2) / 4 ^ 0) % 4 = (u0.val + q1 % 4 + s0.val / 2) % 4 := by
          simp only [pow_zero, Nat.div_one]; omega
        have h2 : ((u0.val + 4 * u' + q2 + s0.val % 2) / 4 ^ 0) % 4 = (u0.val + q2 % 4 + s0.val % 2) % 4 := by
          simp only [pow_zero, Nat.div_one]; omega
        simp only [Fin.val_zero, h0, h1, h2]
      · refine Finset.prod_congr rfl fun r _ => ?_
        have hu0 := u0.isLt; have hs0 := s0.isLt
        have h0 : ((u0.val + 4 * u') / 4 ^ (r.val + 1)) % 4 = (u' / 4 ^ r.val) % 4 := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]; congr 2; omega
        have h1 : ((u0.val + 4 * u' + q1 + s0.val / 2) / 4 ^ (r.val + 1)) % 4 =
            ((u' + q1 / 4 + (((u0.val + q1 % 4 + s0.val / 2) / 4) * 2 + (u0.val + q2 % 4 + s0.val % 2) / 4) / 2) / 4 ^ r.val) % 4 := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]; congr 2; omega
        have h2 : ((u0.val + 4 * u' + q2 + s0.val % 2) / 4 ^ (r.val + 1)) % 4 =
            ((u' + q2 / 4 + (((u0.val + q1 % 4 + s0.val / 2) / 4) * 2 + (u0.val + q2 % 4 + s0.val % 2) / 4) % 2) / 4 ^ r.val) % 4 := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]; congr 2; omega
        simp only [Fin.val_succ, h0, h1, h2]
    rw [hsplit]
    have hterm : ∀ u0 : Fin 4,
        (∑ u' ∈ Finset.range (4 ^ k), F (u0.val + 4 * u')) =
        ∑ s1 : Fin 4,
          flag (((u0.val + q1 % 4 + s0.val / 2) / 4) * 2 + (u0.val + q2 % 4 + s0.val % 2) / 4 = s1.val) *
          chi (ξ 0) (digTag u0 +
                     digTag ⟨(u0.val + q1 % 4 + s0.val / 2) % 4, Nat.mod_lt _ (by decide)⟩ +
                     digTag ⟨(u0.val + q2 % 4 + s0.val % 2) % 4, Nat.mod_lt _ (by decide)⟩) *
          ((4 : ℝ) ^ k * wordMr3Vec k (q1 / 4) (q2 / 4) (fun r => pack2 (ξ r.succ)) s1) := by
      intro u0
      simp_rw [hF u0, ← Finset.mul_sum]
      set s1' : Fin 4 := ⟨((u0.val + q1 % 4 + s0.val / 2) / 4) * 2 + (u0.val + q2 % 4 + s0.val % 2) / 4, hnext u0⟩
      have hih := word_Mr3_walsh_aux k (q1 / 4) (q2 / 4) s1' (fun r => ξ r.succ)
      have hsum_c :
          ∑ u' ∈ Finset.range (4 ^ k),
            ∏ r : Fin k,
              chi (ξ r.succ)
                (digTag ⟨(u' / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ +
                 digTag ⟨((u' + q1 / 4 + s1'.val / 2) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ +
                 digTag ⟨((u' + q2 / 4 + s1'.val % 2) / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩) =
          (4 : ℝ) ^ k * wordMr3Vec k (q1 / 4) (q2 / 4) (fun r => pack2 (ξ r.succ)) s1' := by
        rw [← hih]; field_simp
      rw [Finset.sum_eq_single s1']
      · rw [flag_true rfl, one_mul]; exact congrArg (_ * ·) hsum_c
      · intro s1 _ hs1
        have hne : ((u0.val + q1 % 4 + s0.val / 2) / 4) * 2 + (u0.val + q2 % 4 + s0.val % 2) / 4 ≠ s1.val :=
          fun h => hs1 (Fin.ext h.symm)
        rw [flag_false hne, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ s1') h
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.mul_sum, wordMr3Vec]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    have hM := Mr3_eq ⟨q1 % 4, Nat.mod_lt _ (by decide)⟩ ⟨q2 % 4, Nat.mod_lt _ (by decide)⟩ (ξ 0) s0 s1
    simp only [← Finset.sum_mul, pow_succ']
    rw [hM]; field_simp

/-- Helper: `16384` modulo truncation preserves base-4 digits `r : Fin 7`. -/
private theorem mod16384_digit (n : ℕ) (r : Fin 7) :
    ((n % 16384) / 4 ^ r.val) % 4 = (n / 4 ^ r.val) % 4 := by
  have hpow : 4 ^ r.val * 4 ∣ 16384 := by
    have hr := r.isLt; interval_cases r.val <;> decide
  obtain ⟨m, hm⟩ := hpow
  have hpos : 0 < 4 ^ r.val := Nat.pow_pos (by decide)
  have hdiv : n = (n / 16384) * (4 ^ r.val * 4 * m) + n % 16384 := by
    rw [← hm, mul_comm]; exact (Nat.div_add_mod n 16384).symm
  have hq : n / 4 ^ r.val = 4 * ((n / 16384) * m) + (n % 16384) / 4 ^ r.val := by
    have hrew : (n / 16384) * (4 ^ r.val * 4 * m) = 4 ^ r.val * (4 * ((n / 16384) * m)) := by ring
    conv_lhs => rw [hdiv, hrew]
    rw [Nat.mul_add_div hpos]
  rw [hq, Nat.mul_add_mod]

theorem word_M3_walsh_eq (y : Fin 16384) (s0 : Fin 4) (ξ : Fin 7 × Bool → ZMod 2) :
    (𝔼 u : Fin 16384, chi ξ (fun p =>
      wordTag (u + y + ⟨s0.val / 2, by have := s0.isLt; omega⟩) p.1 p.2 +
      wordTag (2 * u + ⟨s0.val % 2, by have := s0.isLt; omega⟩) p.1 p.2)) =
    wordM3Vec 7 y.val (fun r => pack2 (fun b => ξ (r, b))) s0 := by
  have h1 := word_M3_walsh_aux 7 y.val s0 (fun r b => ξ (r, b))
  have hsum_fin := sum_fin_eq_sum_range (n := 16384) (by decide)
    (fun i : Fin 16384 => chi ξ (fun p =>
      wordTag (i + y + ⟨s0.val / 2, by have := s0.isLt; omega⟩) p.1 p.2 +
      wordTag (2 * i + ⟨s0.val % 2, by have := s0.isLt; omega⟩) p.1 p.2))
  rw [← h1, Fintype.expect_eq_sum_div_card, Fintype.card_fin, one_div_mul_eq_div, hsum_fin]
  rw [show (4 : ℕ) ^ 7 = 16384 by decide, show (4 : ℝ) ^ 7 = 16384 by norm_num,
      show ((16384 : ℕ) : ℝ) = 16384 by norm_num]
  refine congrArg (· / (16384 : ℝ)) ?_
  refine Finset.sum_congr rfl fun u hu => ?_
  have hul : u < 16384 := Finset.mem_range.mp hu
  rw [chi_fin7_prod ξ (fun r b =>
    wordTag (⟨u % 16384, Nat.mod_lt _ (by decide)⟩ + y + ⟨s0.val / 2, by have := s0.isLt; omega⟩) r b +
    wordTag (2 * ⟨u % 16384, Nat.mod_lt _ (by decide)⟩ + ⟨s0.val % 2, by have := s0.isLt; omega⟩) r b)]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hA : (((u % 16384 + y.val) % 16384 + s0.val / 2) % 16384 / 4 ^ r.val) % 4 =
      ((u + y.val + s0.val / 2) / 4 ^ r.val) % 4 := by
    rw [show ((u % 16384 + y.val) % 16384 + s0.val / 2) % 16384 = (u + y.val + s0.val / 2) % 16384 by
      rw [Nat.mod_eq_of_lt hul]; omega]
    exact mod16384_digit _ r
  have hB : (((2 : Fin 16384).val * (u % 16384)) % 16384 + s0.val % 2) % 16384 / 4 ^ r.val % 4 =
      ((2 * u + s0.val % 2) / 4 ^ r.val) % 4 := by
    have h2 : (2 : Fin 16384).val = 2 := rfl
    rw [h2, show (2 * (u % 16384) % 16384 + s0.val % 2) % 16384 = (2 * u + s0.val % 2) % 16384 by
      rw [Nat.mod_eq_of_lt hul]; omega]
    exact mod16384_digit _ r
  simp only [wordTag, Fin.val_add, Fin.val_mul, hA, hB]; rfl

theorem word_Mr3_walsh_eq (q1 q2 : Fin 16384) (s0 : Fin 4) (ξ : Fin 7 × Bool → ZMod 2) :
    (𝔼 u : Fin 16384, chi ξ (fun p =>
      wordTag u p.1 p.2 +
      wordTag (u + q1 + ⟨s0.val / 2, by have := s0.isLt; omega⟩) p.1 p.2 +
      wordTag (u + q2 + ⟨s0.val % 2, by have := s0.isLt; omega⟩) p.1 p.2)) =
    wordMr3Vec 7 q1.val q2.val (fun r => pack2 (fun b => ξ (r, b))) s0 := by
  have h1 := word_Mr3_walsh_aux 7 q1.val q2.val s0 (fun r b => ξ (r, b))
  have hsum_fin := sum_fin_eq_sum_range (n := 16384) (by decide)
    (fun i : Fin 16384 => chi ξ (fun p =>
      wordTag i p.1 p.2 +
      wordTag (i + q1 + ⟨s0.val / 2, by have := s0.isLt; omega⟩) p.1 p.2 +
      wordTag (i + q2 + ⟨s0.val % 2, by have := s0.isLt; omega⟩) p.1 p.2))
  rw [← h1, Fintype.expect_eq_sum_div_card, Fintype.card_fin, one_div_mul_eq_div, hsum_fin]
  rw [show (4 : ℕ) ^ 7 = 16384 by decide, show (4 : ℝ) ^ 7 = 16384 by norm_num,
      show ((16384 : ℕ) : ℝ) = 16384 by norm_num]
  refine congrArg (· / (16384 : ℝ)) ?_
  refine Finset.sum_congr rfl fun u hu => ?_
  have hul : u < 16384 := Finset.mem_range.mp hu
  rw [chi_fin7_prod ξ (fun r b =>
    wordTag ⟨u % 16384, Nat.mod_lt _ (by decide)⟩ r b +
    wordTag (⟨u % 16384, Nat.mod_lt _ (by decide)⟩ + q1 + ⟨s0.val / 2, by have := s0.isLt; omega⟩) r b +
    wordTag (⟨u % 16384, Nat.mod_lt _ (by decide)⟩ + q2 + ⟨s0.val % 2, by have := s0.isLt; omega⟩) r b)]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h0 : (u % 16384 / 4 ^ r.val) % 4 = (u / 4 ^ r.val) % 4 := by rw [Nat.mod_eq_of_lt hul]
  have h1' : (((u % 16384 + q1.val) % 16384 + s0.val / 2) % 16384 / 4 ^ r.val) % 4 =
      ((u + q1.val + s0.val / 2) / 4 ^ r.val) % 4 := by
    rw [show ((u % 16384 + q1.val) % 16384 + s0.val / 2) % 16384 = (u + q1.val + s0.val / 2) % 16384 by
      rw [Nat.mod_eq_of_lt hul]; omega]
    exact mod16384_digit _ r
  have h2' : (((u % 16384 + q2.val) % 16384 + s0.val % 2) % 16384 / 4 ^ r.val) % 4 =
      ((u + q2.val + s0.val % 2) / 4 ^ r.val) % 4 := by
    rw [show ((u % 16384 + q2.val) % 16384 + s0.val % 2) % 16384 = (u + q2.val + s0.val % 2) % 16384 by
      rw [Nat.mod_eq_of_lt hul]; omega]
    exact mod16384_digit _ r
  simp only [wordTag, Fin.val_add, h0, h1', h2']; rfl

/-! ## Section 1B: `2+2+2+1` block grouping and kernel cert decoders for Case 3 and `r = 3` -/

/-- Linear equivalence splitting `Suffix → (Fin 7 × Bool → ZMod 2)` into `2+2+2+1` sub-blocks. -/
def split2221Equiv :
    (Suffix → (Fin 7 × Bool → ZMod 2)) ≃ₗ[ZMod 2]
    (∀ p : Suffix × Fin 4, blk2221Type p.2 → ZMod 2) where
  toFun ξ p :=
    match p.2 with
    | ⟨0, _⟩ => fun (rb : Fin 2 × Bool) => ξ p.1 (⟨rb.1.val, by have := rb.1.isLt; omega⟩, rb.2)
    | ⟨1, _⟩ => fun (rb : Fin 2 × Bool) => ξ p.1 (⟨2 + rb.1.val, by have := rb.1.isLt; omega⟩, rb.2)
    | ⟨2, _⟩ => fun (rb : Fin 2 × Bool) => ξ p.1 (⟨4 + rb.1.val, by have := rb.1.isLt; omega⟩, rb.2)
    | ⟨3, _⟩ => fun (rb : Fin 1 × Bool) => ξ p.1 (6, rb.2)
  invFun η i rb :=
    if h0 : rb.1.val < 2 then
      (η (i, 0) : Fin 2 × Bool → ZMod 2) (⟨rb.1.val, h0⟩, rb.2)
    else if h1 : rb.1.val < 4 then
      (η (i, 1) : Fin 2 × Bool → ZMod 2) (⟨rb.1.val - 2, by omega⟩, rb.2)
    else if h2 : rb.1.val < 6 then
      (η (i, 2) : Fin 2 × Bool → ZMod 2) (⟨rb.1.val - 4, by omega⟩, rb.2)
    else
      (η (i, 3) : Fin 1 × Bool → ZMod 2) (0, rb.2)
  left_inv ξ := by
    funext i ⟨r, b⟩
    fin_cases r <;> rfl
  right_inv η := by
    funext ⟨i, j⟩
    fin_cases j
    · funext ⟨r, b⟩; fin_cases r <;> rfl
    · funext ⟨r, b⟩; fin_cases r <;> rfl
    · funext ⟨r, b⟩; fin_cases r <;> rfl
    · funext ⟨r, b⟩; fin_cases r; rfl
  map_add' ξ₁ ξ₂ := by
    funext ⟨i, j⟩
    fin_cases j <;> rfl
  map_smul' c ξ := by
    funext ⟨i, j⟩
    fin_cases j <;> rfl

/-- Helper: `lfFactor` is invariant under coordinate bijection `e : β₁ ≃ β₂`. -/
private theorem lfFactor_congr_equiv {β₁ β₂ : Type} [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]
    (e : β₁ ≃ β₂) (B : ℝ) (f : (β₂ → ZMod 2) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    lfFactor B f = lfFactor B (fun v : β₁ → ZMod 2 => f (v ∘ e.symm)) := by
  open scoped Classical in
  let φ : (β₁ → ZMod 2) ≃ (β₂ → ZMod 2) :=
    { toFun := fun v => v ∘ e.symm
      invFun := fun x => x ∘ e
      left_inv := fun v => by funext i; simp
      right_inv := fun x => by funext j; simp }
  unfold lfFactor
  have hcard : Fintype.card β₂ = Fintype.card β₁ := (Fintype.card_congr e).symm
  have htop_nn : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (g : (γ → ZMod 2) → ℝ),
      (∀ x, 0 ≤ g x) → ∀ k, 0 ≤ topAvg g k := by
    intro γ _ _ g hg k
    unfold topAvg
    split_ifs with hne
    · exact div_nonneg (le_trans (Finset.sum_nonneg fun _ _ => hg _)
        (Finset.le_sup' (f := fun S : Finset (γ → ZMod 2) => ∑ x ∈ S, g x) hne.choose_spec)) (by positivity)
    · exact le_rfl
  have htop : ∀ k, topAvg f k = topAvg (fun v => f (φ v)) k := by
    intro k
    apply le_antisymm
    · refine topAvg_le _ k (htop_nn _ (fun _ => hf _) k) fun S hS => ?_
      let S' := S.image φ.symm
      have hS' : S'.card = 2 ^ k := by rw [Finset.card_image_of_injective _ φ.symm.injective, hS]
      have hsum : ∑ x ∈ S, f x = ∑ v ∈ S', f (φ v) := by
        rw [Finset.sum_image (fun _ _ _ _ h => φ.symm.injective h)]
        exact Finset.sum_congr rfl fun x _ => by simp
      rw [hsum]; exact sum_le_topAvg _ S' hS'
    · refine topAvg_le _ k (htop_nn _ hf k) fun S' hS' => ?_
      let S := S'.image φ
      have hS : S.card = 2 ^ k := by rw [Finset.card_image_of_injective _ φ.injective, hS']
      have hsum : ∑ v ∈ S', f (φ v) = ∑ x ∈ S, f x :=
        (Finset.sum_image (s := S') (f := f) (fun _ _ _ _ h => φ.injective h)).symm
      rw [hsum]; exact sum_le_topAvg _ S hS
  simp_rw [hcard, htop]; rfl

/-- Exact 2-digit step matrix for `M3` (divided by `16`). -/
def M3Step2 (y0 y1 : ℕ) (x : Fin 2 × Bool → ZMod 2) (s0 s2 : Fin 4) : ℝ :=
  (∑ s1 : Fin 4, (M3Int y0 (pack2 (fun b => x (0, b))).val s0.val s1.val : ℝ) *
                 (M3Int y1 (pack2 (fun b => x (1, b))).val s1.val s2.val : ℝ)) / 16

/-- Exact 1-digit end vector for `M3` (divided by `4`). -/
def M3End1 (y6 : ℕ) (x : Fin 1 × Bool → ZMod 2) (s3 : Fin 4) : ℝ :=
  (∑ s4 : Fin 4, (M3Int y6 (pack2 (fun b => x (0, b))).val s3.val s4.val : ℝ)) / 4

/-- Exact 2-digit step matrix for `Mr3` (divided by `16`). -/
def Mr3Step2 (a0 a1 b0 b1 : ℕ) (x : Fin 2 × Bool → ZMod 2) (s0 s2 : Fin 4) : ℝ :=
  (∑ s1 : Fin 4, (Mr3Int a0 b0 (pack2 (fun b => x (0, b))).val s0.val s1.val : ℝ) *
                 (Mr3Int a1 b1 (pack2 (fun b => x (1, b))).val s1.val s2.val : ℝ)) / 16

/-- Exact 1-digit end vector for `Mr3` (divided by `4`). -/
def Mr3End1 (a6 b6 : ℕ) (x : Fin 1 × Bool → ZMod 2) (s3 : Fin 4) : ℝ :=
  (∑ s4 : Fin 4, (Mr3Int a6 b6 (pack2 (fun b => x (0, b))).val s3.val s4.val : ℝ)) / 4

/-- `wordM3Vec 7` factors into 3 two-digit steps + 1 end digit (`2+2+2+1`). -/
theorem wordM3Vec_factor (y : ℕ) (ξ : Fin 7 × Bool → ZMod 2) (s0 : Fin 4) :
    wordM3Vec 7 y (fun r => pack2 (fun b => ξ (r, b))) s0 =
    ∑ s1 : Fin 4, M3Step2 (y % 4) ((y / 4) % 4) (fun rb => ξ (⟨rb.1.val, by have := rb.1.isLt; omega⟩, rb.2)) s0 s1 *
      ∑ s2 : Fin 4, M3Step2 ((y / 16) % 4) ((y / 64) % 4) (fun rb => ξ (⟨2 + rb.1.val, by have := rb.1.isLt; omega⟩, rb.2)) s1 s2 *
        ∑ s3 : Fin 4, M3Step2 ((y / 256) % 4) ((y / 1024) % 4) (fun rb => ξ (⟨4 + rb.1.val, by have := rb.1.isLt; omega⟩, rb.2)) s2 s3 *
          M3End1 ((y / 4096) % 4) (fun rb => ξ (6, rb.2)) s3 := by
  have h2step : ∀ (k : ℕ) (y' : ℕ) (η : Fin (k + 2) → Fin 4) (s : Fin 4),
      wordM3Vec (k + 2) y' η s =
      ∑ s2 : Fin 4,
        ((∑ s1 : Fin 4, (M3Int (y' % 4) (η 0).val s.val s1.val : ℝ) *
                        (M3Int ((y' / 4) % 4) (η 1).val s1.val s2.val : ℝ)) / 16) *
        wordM3Vec k (y' / 16) (fun r => η r.succ.succ) s2 := by
    intro k y' η s
    simp only [wordM3Vec, Nat.div_div_eq_div_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s1 _ => by
      have h01 : (Fin.succ 0 : Fin (k + 2)) = 1 := rfl
      rw [h01]; ring
  rw [h2step 5 y]
  refine Finset.sum_congr rfl fun s1 _ => ?_
  congr 1
  rw [h2step 3 (y / 16)]
  refine Finset.sum_congr rfl fun s2 _ => ?_
  congr 1
  · simp only [M3Step2, Nat.div_div_eq_div_mul]; rfl
  · rw [h2step 1 (y / 16 / 16)]
    refine Finset.sum_congr rfl fun s3 _ => ?_
    simp only [M3Step2, M3End1, wordM3Vec, mul_one, Nat.div_div_eq_div_mul, Finset.sum_div]
    rfl

/-- `wordMr3Vec 7` factors into 3 two-digit steps + 1 end digit (`2+2+2+1`). -/
theorem wordMr3Vec_factor (q1 q2 : ℕ) (ξ : Fin 7 × Bool → ZMod 2) (s0 : Fin 4) :
    wordMr3Vec 7 q1 q2 (fun r => pack2 (fun b => ξ (r, b))) s0 =
    ∑ s1 : Fin 4, Mr3Step2 (q1 % 4) ((q1 / 4) % 4) (q2 % 4) ((q2 / 4) % 4)
        (fun rb => ξ (⟨rb.1.val, by have := rb.1.isLt; omega⟩, rb.2)) s0 s1 *
      ∑ s2 : Fin 4, Mr3Step2 ((q1 / 16) % 4) ((q1 / 64) % 4) ((q2 / 16) % 4) ((q2 / 64) % 4)
          (fun rb => ξ (⟨2 + rb.1.val, by have := rb.1.isLt; omega⟩, rb.2)) s1 s2 *
        ∑ s3 : Fin 4, Mr3Step2 ((q1 / 256) % 4) ((q1 / 1024) % 4) ((q2 / 256) % 4) ((q2 / 1024) % 4)
            (fun rb => ξ (⟨4 + rb.1.val, by have := rb.1.isLt; omega⟩, rb.2)) s2 s3 *
          Mr3End1 ((q1 / 4096) % 4) ((q2 / 4096) % 4) (fun rb => ξ (6, rb.2)) s3 := by
  have h2step : ∀ (k : ℕ) (a b : ℕ) (η : Fin (k + 2) → Fin 4) (s : Fin 4),
      wordMr3Vec (k + 2) a b η s =
      ∑ s2 : Fin 4,
        ((∑ s1 : Fin 4, (Mr3Int (a % 4) (b % 4) (η 0).val s.val s1.val : ℝ) *
                        (Mr3Int ((a / 4) % 4) ((b / 4) % 4) (η 1).val s1.val s2.val : ℝ)) / 16) *
        wordMr3Vec k (a / 16) (b / 16) (fun r => η r.succ.succ) s2 := by
    intro k a b η s
    simp only [wordMr3Vec, Nat.div_div_eq_div_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s1 _ => by
      have h01 : (Fin.succ 0 : Fin (k + 2)) = 1 := rfl
      rw [h01]; ring
  rw [h2step 5 q1 q2]
  refine Finset.sum_congr rfl fun s1 _ => ?_
  congr 1
  rw [h2step 3 (q1 / 16) (q2 / 16)]
  refine Finset.sum_congr rfl fun s2 _ => ?_
  congr 1
  · simp only [Mr3Step2, Nat.div_div_eq_div_mul]; rfl
  · rw [h2step 1 (q1 / 16 / 16) (q2 / 16 / 16)]
    refine Finset.sum_congr rfl fun s3 _ => ?_
    simp only [Mr3Step2, Mr3End1, wordMr3Vec, mul_one, Nat.div_div_eq_div_mul, Finset.sum_div]
    rfl

/-- Bridge `Fin 4 ≃ Fin 2 × Bool` aligned with `x0 = xi % 4`, `x1 = xi / 4`. -/
private def equiv4To2Bool : Fin 4 ≃ Fin 2 × Bool where
  toFun k := (⟨k.val / 2, by have := k.isLt; omega⟩, decide (k.val % 2 = 1))
  invFun rb := ⟨2 * rb.1.val + (if rb.2 then 1 else 0), by have := rb.1.isLt; cases rb.2 <;> simp <;> omega⟩
  left_inv k := by fin_cases k <;> decide
  right_inv rb := by rcases rb with ⟨i, b⟩; fin_cases i <;> cases b <;> decide

private def equiv2To1Bool : Fin 2 ≃ Fin 1 × Bool where
  toFun k := (0, decide (k.val = 1))
  invFun rb := ⟨if rb.2 then 1 else 0, by cases rb.2 <;> decide⟩
  left_inv k := by fin_cases k <;> decide
  right_inv rb := by rcases rb with ⟨i, b⟩; fin_cases i; cases b <;> decide

private theorem rowSumAbsMul4_eq (A B : ℕ → ℕ → ℤ) (s : Fin 4) :
    (rowSumAbsMul4 (rowOfMat4 (mkMat4 A) s.val) (mkMat4 B) : ℝ) =
      ∑ s2 : Fin 4, |∑ s1 : Fin 4, (A s.val s1.val : ℝ) * (B s1.val s2.val : ℝ)| := by
  have h1 : ∀ s2 : Fin 4,
      ((A s.val 0 * B 0 s2.val + A s.val 1 * B 1 s2.val + A s.val 2 * B 2 s2.val + A s.val 3 * B 3 s2.val).natAbs : ℝ) =
      |∑ s1 : Fin 4, (A s.val s1.val : ℝ) * (B s1.val s2.val : ℝ)| := by
    intro s2
    rw [Fin.sum_univ_four, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    push_cast; rfl
  rw [Fin.sum_univ_four, ← h1 0, ← h1 1, ← h1 2, ← h1 3]
  fin_cases s <;> simp [rowSumAbsMul4, rowOfMat4, mkMat4]

private theorem case3_step_cert_at (y0 y1 s : Fin 4) :
    lfCertNat 4 (fun xi : Fin 16 =>
      rowSumAbsMul4 (rowOfMat4 (mkMat4 (M3Int y0.val (xi.val % 4))) s.val)
                    (mkMat4 (M3Int y1.val (xi.val / 4)))) taus4 16 4 5 100 ≤ 120 := by
  have hok := cert_case3_step
  unfold case3StepOk at hok
  simp only [List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq] at hok
  have h := hok _ ⟨y0.val, y0.isLt, rfl⟩ _ ⟨y1.val, y1.isLt, rfl⟩ s.val s.isLt
  have hlist :
      ((List.range 4).map fun x => mkMat4 (M3Int y1.val x)).flatMap
        (fun matB => ((List.range 4).map fun x => mkMat4 (M3Int y0.val x)).map
          fun matA => rowSumAbsMul4 (rowOfMat4 matA s.val) matB) =
      (List.finRange 16).map (fun xi : Fin 16 =>
        rowSumAbsMul4 (rowOfMat4 (mkMat4 (M3Int y0.val (xi.val % 4))) s.val)
                      (mkMat4 (M3Int y1.val (xi.val / 4)))) := by
    rfl
  rw [hlist] at h
  exact h

private theorem case3_end_cert_at (y6 s : Fin 4) :
    lfCertNat 2 (fun xi : Fin (2 ^ 2) =>
      ((∑ s4 : Fin 4, M3Int y6.val xi.val s.val s4.val).natAbs)) taus2 4 4 5 100 ≤ 100 := by
  have hok := cert_case3_end
  unfold case3EndOk at hok
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
  have h := hok y6.val y6.isLt s.val s.isLt
  have hsum : ∀ xi : Fin (2 ^ 2),
      (List.range 4).foldl (fun acc s2 => acc + M3Int y6.val xi.val s.val s2) 0 =
      ∑ s4 : Fin 4, M3Int y6.val xi.val s.val s4.val := fun xi => by
    rw [Fin.sum_univ_four]; simp [List.range_succ]
  simpa only [hsum] using h

private theorem r3_step_cert_at (a0 a1 b0 b1 s : Fin 4) :
    lfCertNat 4 (fun xi : Fin 16 =>
      rowSumAbsMul4 (rowOfMat4 (mkMat4 (Mr3Int a0.val b0.val (xi.val % 4))) s.val)
                    (mkMat4 (Mr3Int a1.val b1.val (xi.val / 4)))) taus4 16 4 5 100 ≤ 135 := by
  have hok := cert_r3_step
  unfold r3StepOk at hok
  simp only [List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq] at hok
  have h := hok _ ⟨a0.val + 4 * b0.val, by have := a0.isLt; have := b0.isLt; omega, rfl⟩
               _ ⟨a1.val + 4 * b1.val, by have := a1.isLt; have := b1.isLt; omega, rfl⟩ s.val s.isLt
  have ha0 : (a0.val + 4 * b0.val) % 4 = a0.val := by have := a0.isLt; omega
  have hb0 : (a0.val + 4 * b0.val) / 4 = b0.val := by have := a0.isLt; omega
  have ha1 : (a1.val + 4 * b1.val) % 4 = a1.val := by have := a1.isLt; omega
  have hb1 : (a1.val + 4 * b1.val) / 4 = b1.val := by have := a1.isLt; omega
  simp only [ha0, hb0, ha1, hb1] at h
  have hlist :
      ((List.range 4).map fun x => mkMat4 (Mr3Int a1.val b1.val x)).flatMap
        (fun matB => ((List.range 4).map fun x => mkMat4 (Mr3Int a0.val b0.val x)).map
          fun matA => rowSumAbsMul4 (rowOfMat4 matA s.val) matB) =
      (List.finRange 16).map (fun xi : Fin 16 =>
        rowSumAbsMul4 (rowOfMat4 (mkMat4 (Mr3Int a0.val b0.val (xi.val % 4))) s.val)
                      (mkMat4 (Mr3Int a1.val b1.val (xi.val / 4)))) := by
    rfl
  rw [hlist] at h
  exact h

private theorem r3_end_cert_at (a6 b6 s : Fin 4) :
    lfCertNat 2 (fun xi : Fin (2 ^ 2) =>
      ((∑ s4 : Fin 4, Mr3Int a6.val b6.val xi.val s.val s4.val).natAbs)) taus2 4 4 5 100 ≤ 100 := by
  have hok := cert_r3_end
  unfold r3EndOk at hok
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
  have h := hok a6.val a6.isLt b6.val b6.isLt s.val s.isLt
  have hsum : ∀ xi : Fin (2 ^ 2),
      (List.range 4).foldl (fun acc s2 => acc + Mr3Int a6.val b6.val xi.val s.val s2) 0 =
      ∑ s4 : Fin 4, Mr3Int a6.val b6.val xi.val s.val s4.val := fun xi => by
    rw [Fin.sum_univ_four]; simp [List.range_succ]
  simpa only [hsum] using h

private theorem pack2_bitsEquiv4 (n : Fin 16) :
    (pack2 (fun b => bitsEquiv 4 n (equiv4To2Bool.symm (0, b)))).val = n.val % 4 ∧
    (pack2 (fun b => bitsEquiv 4 n (equiv4To2Bool.symm (1, b)))).val = n.val / 4 := by
  revert n; decide +kernel

private theorem pack2_bitsEquiv2 (n : Fin 4) :
    (pack2 (fun b => bitsEquiv 2 n (equiv2To1Bool.symm (0, b)))).val = n.val := by
  revert n; decide +kernel

theorem lfFactor_M3Step2_le (y0 y1 : Fin 4) (s : Fin 4) :
    lfFactor (4 / 5 : ℝ) (fun x : Fin 2 × Bool → ZMod 2 => ∑ s2 : Fin 4, |M3Step2 y0.val y1.val x s s2|) ≤ 120 / 100 := by
  rw [lfFactor_congr_equiv equiv4To2Bool (4 / 5) _ (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  have hcert := lfFactor_le_lfCertNat (d := 4) (denom := 16) (bnum := 4) (bden := 5) (scale := 100)
    (fun v : Fin 4 → ZMod 2 => ∑ s2 : Fin 4, |M3Step2 y0.val y1.val (v ∘ equiv4To2Bool.symm) s s2|)
    (fun xi : Fin 16 => rowSumAbsMul4 (rowOfMat4 (mkMat4 (M3Int y0.val (xi.val % 4))) s.val)
                                      (mkMat4 (M3Int y1.val (xi.val / 4))))
    taus4 (by decide) (by decide) (by decide) (by decide) (fun n => by
      simp only [M3Step2, abs_div, show |(16 : ℝ)| = 16 by norm_num, ← Finset.sum_div,
        Function.comp_apply, (pack2_bitsEquiv4 n).1, (pack2_bitsEquiv4 n).2]
      rw [rowSumAbsMul4_eq]; norm_num)
  refine hcert.trans ?_
  have h120 : (lfCertNat 4 (fun xi : Fin 16 =>
      rowSumAbsMul4 (rowOfMat4 (mkMat4 (M3Int y0.val (xi.val % 4))) s.val)
                    (mkMat4 (M3Int y1.val (xi.val / 4)))) taus4 16 4 5 100 : ℝ) ≤ 120 := by
    exact_mod_cast case3_step_cert_at y0 y1 s
  exact div_le_div_of_nonneg_right h120 (by norm_num)

theorem lfFactor_M3End1_le (y6 s : Fin 4) :
    lfFactor (4 / 5 : ℝ) (fun x : Fin 1 × Bool → ZMod 2 => |M3End1 y6.val x s|) ≤ 1 := by
  rw [lfFactor_congr_equiv equiv2To1Bool (4 / 5) _ (fun _ => abs_nonneg _)]
  have hcert := lfFactor_le_lfCertNat (d := 2) (denom := 4) (bnum := 4) (bden := 5) (scale := 100)
    (fun v : Fin 2 → ZMod 2 => |M3End1 y6.val (v ∘ equiv2To1Bool.symm) s|)
    (fun xi : Fin 4 => (∑ s4 : Fin 4, M3Int y6.val xi.val s.val s4.val).natAbs)
    taus2 (by decide) (by decide) (by decide) (by decide) (fun n => by
      simp only [M3End1, abs_div, show |(4 : ℝ)| = 4 by norm_num, Function.comp_apply, pack2_bitsEquiv2 n]
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sum]; norm_num)
  refine hcert.trans ?_
  have h100 : (lfCertNat 2 (fun xi : Fin 4 =>
      (∑ s4 : Fin 4, M3Int y6.val xi.val s.val s4.val).natAbs) taus2 4 4 5 100 : ℝ) ≤ 100 := by
    exact_mod_cast case3_end_cert_at y6 s
  rw [show ((100 : ℕ) : ℝ) = 100 by norm_num, div_le_one (by norm_num)]; exact h100

theorem lfFactor_Mr3Step2_le (a0 a1 b0 b1 s : Fin 4) :
    lfFactor (4 / 5 : ℝ) (fun x : Fin 2 × Bool → ZMod 2 => ∑ s2 : Fin 4, |Mr3Step2 a0.val a1.val b0.val b1.val x s s2|) ≤ 135 / 100 := by
  rw [lfFactor_congr_equiv equiv4To2Bool (4 / 5) _ (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  have hcert := lfFactor_le_lfCertNat (d := 4) (denom := 16) (bnum := 4) (bden := 5) (scale := 100)
    (fun v : Fin 4 → ZMod 2 => ∑ s2 : Fin 4, |Mr3Step2 a0.val a1.val b0.val b1.val (v ∘ equiv4To2Bool.symm) s s2|)
    (fun xi : Fin 16 => rowSumAbsMul4 (rowOfMat4 (mkMat4 (Mr3Int a0.val b0.val (xi.val % 4))) s.val)
                                      (mkMat4 (Mr3Int a1.val b1.val (xi.val / 4))))
    taus4 (by decide) (by decide) (by decide) (by decide) (fun n => by
      simp only [Mr3Step2, abs_div, show |(16 : ℝ)| = 16 by norm_num, ← Finset.sum_div,
        Function.comp_apply, (pack2_bitsEquiv4 n).1, (pack2_bitsEquiv4 n).2]
      rw [rowSumAbsMul4_eq]; norm_num)
  refine hcert.trans ?_
  have h135 : (lfCertNat 4 (fun xi : Fin 16 =>
      rowSumAbsMul4 (rowOfMat4 (mkMat4 (Mr3Int a0.val b0.val (xi.val % 4))) s.val)
                    (mkMat4 (Mr3Int a1.val b1.val (xi.val / 4)))) taus4 16 4 5 100 : ℝ) ≤ 135 := by
    exact_mod_cast r3_step_cert_at a0 a1 b0 b1 s
  exact div_le_div_of_nonneg_right h135 (by norm_num)

theorem lfFactor_Mr3End1_le (a6 b6 s : Fin 4) :
    lfFactor (4 / 5 : ℝ) (fun x : Fin 1 × Bool → ZMod 2 => |Mr3End1 a6.val b6.val x s|) ≤ 1 := by
  rw [lfFactor_congr_equiv equiv2To1Bool (4 / 5) _ (fun _ => abs_nonneg _)]
  have hcert := lfFactor_le_lfCertNat (d := 2) (denom := 4) (bnum := 4) (bden := 5) (scale := 100)
    (fun v : Fin 2 → ZMod 2 => |Mr3End1 a6.val b6.val (v ∘ equiv2To1Bool.symm) s|)
    (fun xi : Fin 4 => (∑ s4 : Fin 4, Mr3Int a6.val b6.val xi.val s.val s4.val).natAbs)
    taus2 (by decide) (by decide) (by decide) (by decide) (fun n => by
      simp only [Mr3End1, abs_div, show |(4 : ℝ)| = 4 by norm_num, Function.comp_apply, pack2_bitsEquiv2 n]
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sum]; norm_num)
  refine hcert.trans ?_
  have h100 : (lfCertNat 2 (fun xi : Fin 4 =>
      (∑ s4 : Fin 4, Mr3Int a6.val b6.val xi.val s.val s4.val).natAbs) taus2 4 4 5 100 : ℝ) ≤ 100 := by
    exact_mod_cast r3_end_cert_at a6 b6 s
  rw [show ((100 : ℕ) : ℝ) = 100 by norm_num, div_le_one (by norm_num)]; exact h100

/-! ## Section 2: Monotone Jump Lemma, Case 3 (`r = 1 + loop`), and `r = 3` (no loop) -/

/-- Six-line Monotone Jump Lemma: for thresholds `T : Fin k → ℕ` and `d < D`,
either `∀ j, d < T j` or there is `j0` with `T j0 < D` such that `∀ j, T j ≤ d ↔ T j ≤ T j0`. -/
theorem monotone_jump_cover {k : ℕ} (T : Fin k → ℕ) {d D : ℕ} (hd : d < D) :
    (∀ j, d < T j) ∨ ∃ j0 : Fin k, T j0 < D ∧ ∀ j, (T j ≤ d) ↔ (T j ≤ T j0) := by
  let S : Finset (Fin k) := Finset.univ.filter (fun j => T j ≤ d)
  by_cases hS : S.Nonempty
  · right
    obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image S T hS
    have hTj0 : T j0 ≤ d := (Finset.mem_filter.mp hj0).2
    refine ⟨j0, lt_of_le_of_lt hTj0 hd, fun j => ⟨fun hj => hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩),
      fun hj => le_trans hj hTj0⟩⟩
  · left
    intro j
    by_contra h
    exact hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩

/-- Helper: `qWord (x + δ) = qWord x + (if 262144 - (rWord x).val ≤ δ then 1 else 0)` for `δ < 262144`. -/
private theorem qWord_add_small_eq (x : ℤ) {δ : ℕ} (hδ : δ < 262144) :
    qWord (x + δ) = qWord x + (if 262144 - (rWord x).val ≤ δ then 1 else 0) := by
  have hdx := word_decomp x
  have hmod : (x + δ + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
      (262144 * ((qWord x).val : ℤ) + ((rWord x).val : ℤ) + (δ : ℤ)) % (2 ^ 32 : ℤ) := by
    have h1 : x + δ + 262144 * 10922 + 131072 = (x + 262144 * 10922 + 131072) + δ := by ring
    rw [h1, Int.add_emod, hdx, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ δ) (by omega : (δ : ℤ) < 2 ^ 32)]
  set q := (qWord x).val
  set r := (rWord x).val
  have hq : q < 16384 := (qWord x).isLt
  have hr : r < 262144 := (rWord x).isLt
  by_cases hlt : 262144 - r ≤ δ
  · simp only [hlt, ↓reduceIte]
    apply Fin.ext; unfold qWord; simp only [Fin.val_add, Fin.val_one]; rw [hmod]
    by_cases hqtop : q + 1 < 16384
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · have : (262144 * (q : ℤ) + r + δ) % (2 ^ 32 : ℤ) = (r + δ - 262144 : ℤ) := by
        have h2 : 262144 * (q : ℤ) + r + δ = (r + δ - 262144 : ℤ) + 2 ^ 32 := by omega
        rw [h2, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [this]; omega
  · simp only [hlt, ↓reduceIte, add_zero]
    apply Fin.ext; unfold qWord; dsimp only; rw [hmod]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-- Fast modular quotient/remainder helper (avoids nested `% 2^32 / 262144` in `omega`). -/
private theorem qr_of_linear {x : ℤ} {Q R : ℕ}
    (hsum : (x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) = (262144 * (Q : ℤ) + (R : ℤ)) % (2 ^ 32 : ℤ)) :
    (qWord x).val = (Q + R / 262144) % 16384 ∧ (rWord x).val = R % 262144 := by
  set Q' := Q + R / 262144
  set R' := R % 262144
  have hQR : 262144 * (Q : ℤ) + (R : ℤ) = 262144 * (Q' : ℤ) + (R' : ℤ) := by
    have : 262144 * (R / 262144) + R % 262144 = R := Nat.div_add_mod R 262144
    omega
  have hR' : R' < 262144 := Nat.mod_lt R (by decide)
  have hmod : (262144 * (Q' : ℤ) + (R' : ℤ)) % (2 ^ 32 : ℤ) =
      262144 * ((Q' % 16384 : ℕ) : ℤ) + (R' : ℤ) := by
    have hdiv : Q' = 16384 * (Q' / 16384) + Q' % 16384 := (Nat.div_add_mod Q' 16384).symm
    have heq : 262144 * (Q' : ℤ) + (R' : ℤ) =
        (262144 * ((Q' % 16384 : ℕ) : ℤ) + (R' : ℤ)) + ((Q' / 16384 : ℕ) : ℤ) * (2 ^ 32 : ℤ) := by
      have : (Q' : ℤ) = 16384 * ((Q' / 16384 : ℕ) : ℤ) + ((Q' % 16384 : ℕ) : ℤ) := by exact_mod_cast hdiv
      rw [this]; ring
    rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by
      have := Nat.mod_lt Q' (by decide : 0 < 16384); omega)]
  have htot : (x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
      262144 * ((Q' % 16384 : ℕ) : ℤ) + (R' : ℤ) := hsum.trans (by rw [hQR, hmod])
  constructor
  · unfold qWord; dsimp only; rw [htot]
    have hdiv : (262144 * ((Q' % 16384 : ℕ) : ℤ) + (R' : ℤ)) / 262144 = ((Q' % 16384 : ℕ) : ℤ) := by
      rw [Int.mul_add_ediv_left _ _ (by decide), Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
    rw [hdiv]; exact Int.toNat_natCast _
  · unfold rWord; dsimp only; rw [htot]
    have hrem : (262144 * ((Q' % 16384 : ℕ) : ℤ) + (R' : ℤ)) % 262144 = (R' : ℤ) := by
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hrem]; exact Int.toNat_natCast _

/-- Fast word-difference decomposition: `a - b` in `Word = Fin (2^32)` equals `(a.val - b.val) % 2^32` in `ℤ`. -/
private theorem word_sub_val_int (a b : Word) :
    ((a - b : Word).val : ℤ) = (((a.val : ℤ) - (b.val : ℤ)) % (2 ^ 32 : ℤ)) := by
  have ha := a.isLt; have hb := b.isLt
  have hsub : (a - b : Word).val = (a.val + (2 ^ 32 - b.val)) % 2 ^ 32 := by
    rw [Fin.val_sub, add_comm]
  rw [hsub]
  by_cases hle : b.val ≤ a.val
  · have hnat : (a.val + (2 ^ 32 - b.val)) % 2 ^ 32 = a.val - b.val := by
      have : a.val + (2 ^ 32 - b.val) = (a.val - b.val) + 2 ^ 32 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hnat, Nat.cast_sub hle, Int.emod_eq_of_lt (by omega) (by omega)]
  · have hnat : (a.val + (2 ^ 32 - b.val)) % 2 ^ 32 = 2 ^ 32 + a.val - b.val := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hnat, Nat.cast_sub (by omega : b.val ≤ 2 ^ 32 + a.val)]
    have heq : (a.val : ℤ) - (b.val : ℤ) = ((2 ^ 32 : ℤ) + (a.val : ℤ) - (b.val : ℤ)) + (-1) * (2 ^ 32 : ℤ) := by ring
    rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    push_cast; ring

private theorem word_sub_mod_qr (a b : Word) :
    ((a.val : ℤ) - (b.val : ℤ)) ≡
      262144 * (((a - b : Word).val / 262144 : ℕ) : ℤ) + (((a - b : Word).val % 262144 : ℕ) : ℤ) [ZMOD 2 ^ 32] := by
  unfold Int.ModEq
  rw [← word_sub_val_int a b]
  have hdm : 262144 * ((a - b : Word).val / 262144) + (a - b : Word).val % 262144 = (a - b : Word).val :=
    Nat.div_add_mod _ 262144
  have hcast : 262144 * (((a - b : Word).val / 262144 : ℕ) : ℤ) + (((a - b : Word).val % 262144 : ℕ) : ℤ) =
      ((a - b : Word).val : ℤ) := by exact_mod_cast hdm
  rw [hcast, Int.emod_eq_of_lt (by omega) (by have := (a - b : Word).isLt; omega)]

/-- Helper: Case 3 (`r = 1 + loop`) word decomposition of `-y` aligned with `C_half = 131072*10922 + 65536`. -/
private def halfQR (y : Word) : Fin 16384 × Fin 262144 :=
  qrEquiv (-(131072 * 10922 + 65536 : ℤ)) y

/-- Case 3 (`r = 1 + loop`): `s = {(a, b), (a, a)}` with `b < a`. -/
theorem branch_case3 {ρ : Type} [Fintype ρ] [Nonempty ρ]
    (v : Exposure.Trace ρ) (a b : ℕ) (w : Finset Op) (hba : b < a)
    (hw : orderedEdges w) (he : ∀ p ∈ w, p.1 < a) (ha : Seam.ready v a) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧
      edgesum {(a, b), (a, a)} (v.get R z) ∈ Grouped.targets w (v.get R z))) ≤
      2 ^ 10 * Real.sqrt ((4 / 5 : ℝ) ^ (5516 - w.card) *
        ((1285 / 1024 : ℝ) * (120 / 100 : ℝ) ^ 3) ^ 394) := by
  have hab_ne : (a, b) ≠ (a, a) := fun h => (Nat.ne_of_lt hba) (congrArg Prod.snd h)
  let P : RingTape → ρ → Space → Prop :=
    fun R z x => label x (v.get R z b) + label x x ∈ Grouped.targets w (v.get R z)
  let cov (bvec : Space) (i : Suffix) (yi : Word) (z0 : Fin 7 × Bool → ZMod 2) : Prop :=
    let u1 := -(yi.val : ℤ) - ((bvec i).val : ℤ)
    let u2 := -(yi.val : ℤ) - (yi.val : ℤ)
    let T0 := 262144 - (rWord u1).val
    let T1 := (262144 - (rWord u2).val) / 2
    (z0 = fun p => wordTag (qWord u1) p.1 p.2 + wordTag (qWord u2) p.1 p.2) ∨
    (T0 < 22272 ∧ z0 = fun p => wordTag (qWord u1 + 1) p.1 p.2 +
      wordTag (qWord u2 + (if T1 ≤ T0 then 1 else 0)) p.1 p.2) ∨
    (T1 < 22272 ∧ z0 = fun p => wordTag (qWord u1 + (if T0 ≤ T1 then 1 else 0)) p.1 p.2 +
      wordTag (qWord u2 + 1) p.1 p.2)
  let Q : RingTape → ρ → Space → Prop :=
    fun R z y => ∃ m ∈ Grouped.targets w (v.get R z), ∀ i : Suffix, cov (v.get R z b) i (y i) (flatMarks m i)
  have hrew : ∀ R z, flag (v.ok R z a ∧ edgesum {(a, b), (a, a)} (v.get R z) ∈ Grouped.targets w (v.get R z)) =
      flag (v.ok R z a ∧ P R z (v.get R z a)) := fun R z => by
    simp only [P, edgesum, Finset.sum_pair hab_ne]
  simp_rw [hrew]
  refine blur_cs_single v a ha P Q ?_ ?_ (by positivity) ?_
  · intro R z z' x hlt hp
    unfold P at hp ⊢
    rw [← hlt b hba, ← Grouped.same w a hw he _ _ hlt]
    exact hp
  · intro R z x hp d
    refine ⟨label x (v.get R z b) + label x x, hp, fun i => ?_⟩
    set y := x + widen d
    set u1 := -((y i).val : ℤ) - ((v.get R z b i).val : ℤ)
    set u2 := -((y i).val : ℤ) - ((y i).val : ℤ)
    have hdi : (d i).val < 22272 := (d i).isLt
    have htag : flatMarks (label x (v.get R z b) + label x x) i =
        fun p => wordTag (qWord (u1 + (d i).val)) p.1 p.2 + wordTag (qWord (u2 + (2 * (d i).val : ℕ))) p.1 p.2 := by
      funext p
      have h1 := pair_sub_widen x (v.get R z b) d i
      have h2 := pair_loop_sub_widen x d i
      change Rectangle.tag (Rectangle.pair x (v.get R z b) i) p.1 p.2 +
             Rectangle.tag (Rectangle.pair x x i) p.1 p.2 = _
      rw [tag_congr h1, tag_congr h2, tag_eq_wordTag, tag_eq_wordTag]
      push_cast; rfl
    rw [htag, qWord_add_small_eq u1 (by omega), qWord_add_small_eq u2 (by omega)]
    have hev2 : (rWord u2).val % 2 = 0 := by
      have hd := word_decomp u2
      have hm2 : (u2 + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) % 2 = 0 := by
        rw [Int.emod_emod_of_dvd _ (by decide : (2 : ℤ) ∣ 2 ^ 32)]; omega
      omega
    have hT1_iff : (262144 - (rWord u2).val ≤ 2 * (d i).val) ↔ ((262144 - (rWord u2).val) / 2 ≤ (d i).val) := by
      have := (rWord u2).isLt; omega
    let T : Fin 2 → ℕ := ![262144 - (rWord u1).val, (262144 - (rWord u2).val) / 2]
    dsimp only [cov]
    rcases monotone_jump_cover T hdi with hnone | ⟨j0, hj0, heqv⟩
    · left
      have h0 : ¬(262144 - (rWord u1).val ≤ (d i).val) := by have := hnone 0; simp [T] at this; omega
      have h1 : ¬(262144 - (rWord u2).val ≤ 2 * (d i).val) := by
        rw [hT1_iff]; have := hnone 1; simp [T] at this; omega
      simp only [h0, h1, ↓reduceIte, add_zero]; rfl
    · fin_cases j0
      · right; left
        have h0 : 262144 - (rWord u1).val ≤ (d i).val := (heqv 0).mpr le_rfl
        have h1 : (262144 - (rWord u2).val ≤ 2 * (d i).val) ↔ ((262144 - (rWord u2).val) / 2 ≤ 262144 - (rWord u1).val) := by
          rw [hT1_iff]; exact heqv 1
        simp only [T] at hj0 ⊢
        refine ⟨hj0, ?_⟩
        simp only [h0, h1, ↓reduceIte]; rfl
      · right; right
        have h1 : 262144 - (rWord u2).val ≤ 2 * (d i).val := hT1_iff.mpr ((heqv 1).mpr le_rfl)
        have h0 : (262144 - (rWord u1).val ≤ (d i).val) ↔ (262144 - (rWord u1).val ≤ (262144 - (rWord u2).val) / 2) :=
          heqv 0
        simp only [T] at hj0 ⊢
        refine ⟨hj0, ?_⟩
        simp only [h0, h1, ↓reduceIte]; rfl
  · intro R z
    let cnt (i : Suffix) (yi : Word) (z0 : Fin 7 × Bool → ZMod 2) : ℝ :=
      let u1 := -(yi.val : ℤ) - ((v.get R z b i).val : ℤ)
      let u2 := -(yi.val : ℤ) - (yi.val : ℤ)
      let T0 := 262144 - (rWord u1).val
      let T1 := (262144 - (rWord u2).val) / 2
      flag (z0 = fun p => wordTag (qWord u1) p.1 p.2 + wordTag (qWord u2) p.1 p.2) +
      flag (T0 < 22272 ∧ z0 = fun p => wordTag (qWord u1 + 1) p.1 p.2 +
        wordTag (qWord u2 + (if T1 ≤ T0 then 1 else 0)) p.1 p.2) +
      flag (T1 < 22272 ∧ z0 = fun p => wordTag (qWord u1 + (if T0 ≤ T1 then 1 else 0)) p.1 p.2 +
        wordTag (qWord u2 + 1) p.1 p.2)
    have hcov_le : ∀ i yi z0, flag (cov (v.get R z b) i yi z0) ≤ cnt i yi z0 := fun i yi z0 => by
      dsimp only [cov, cnt]
      refine (flag_union id).trans ?_
      rw [add_assoc]
      exact add_le_add le_rfl (flag_union id)
    have hsc := space_cover_le_targets w (v.get R z) (cov (v.get R z b)) cnt
      (fun _ _ _ => add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _)) hcov_le
    refine hsc.trans ?_
    let μ : Suffix → (Fin 7 × Bool → ZMod 2) → ℝ := fun i z0 => 𝔼 yi : Word, cnt i yi z0
    rcases targets_fourier_le w (v.get R z) μ
      (fun i z0 => Finset.expect_nonneg fun _ _ => add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _))
      with ⟨W, hdimW, hfour⟩
    refine hfour.trans ?_
    -- Parametrize `yi : Word` by `(q_w, r_w) := qrEquiv (-C_half) yi` where `C_half = 131072 * 10922 + 65536`!
    -- Wait: `-yi + C_half = (-yi - (-C_half))`, so `qrEquiv (-(131072 * 10922 + 65536) + (262144 * 10922 + 131072))`
    -- has `(-yi - y_off + C_off) = -yi + C_half` when `y_off = C_half`!
    let cHalf : ℤ := 131072 * 10922 + 65536
    -- For each `i : Suffix`, define `qB i` and `rB i` via `-b_i + C_half = 262144 * qB + rB` (mod 2^32):
    let qB (i : Suffix) : Fin 16384 := qWord (-((v.get R z b i).val : ℤ) - cHalf)
    let rB (i : Suffix) : Fin 262144 := rWord (-((v.get R z b i).val : ℤ) - cHalf)
    -- Given `r : Fin 262144` (the residue of `-yi + C_half`), compute exact `(c1, r1, c2, r2)`:
    --   u1 + C_off = (-yi + C_half) + (-b_i + C_half) = 262144*(q_w + qB + c1) + r1
    --   u2 + C_off = 2*(-yi + C_half) = 262144*(2*q_w + c2) + r2
    -- For each of the 3 cover events, shift `(q1, q2) = (q_w + qB + d1, 2*q_w + d2)` with `d1, d2 ∈ {0,1,2}`
    -- into `(u + qB + Δ, 2*u + s0)` with `Δ ∈ {-1, 0, 1, 2}` (indexed by `α : Fin 4` as `α.val - 1`) and `s0 ∈ {0, 1}`!
    let pairOf (d1 d2 : ℕ) : Fin 4 × Fin 4 :=
      if h2 : d2 < 2 then (⟨(d1 + 1) % 4, Nat.mod_lt _ (by decide)⟩, ⟨d2, by omega⟩)
      else (⟨d1 % 4, Nat.mod_lt _ (by decide)⟩, 0)
    let wtOf (i : Suffix) (α : Fin 4) (s0 : Fin 4) : ℝ :=
      𝔼 r : Fin 262144,
        let c1 := (r.val + (rB i).val) / 262144
        let r1 := (r.val + (rB i).val) % 262144
        let c2 := (2 * r.val) / 262144
        let r2 := (2 * r.val) % 262144
        let T0 := 262144 - r1
        let T1 := (262144 - r2) / 2
        flag (pairOf c1 c2 = (α, s0)) +
        flag (T0 < 22272 ∧ pairOf (c1 + 1) (c2 + if T1 ≤ T0 then 1 else 0) = (α, s0)) +
        flag (T1 < 22272 ∧ pairOf (c1 + if T0 ≤ T1 then 1 else 0) (c2 + 1) = (α, s0))
    have hwt_nn : ∀ i α s0, 0 ≤ wtOf i α s0 := fun i α s0 =>
      Finset.expect_nonneg fun _ _ => add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _)
    have hwt_mass : ∀ i, ∑ α : Fin 4, ∑ s0 : Fin 4, wtOf i α s0 ≤ 1285 / 1024 := by
      intro i
      simp only [wtOf, ← Finset.expect_sum_comm]
      have hsum_eq : ∀ r : Fin 262144,
          let r1 := (r.val + (rB i).val) % 262144
          let r2 := (2 * r.val) % 262144
          let T0 := 262144 - r1
          let T1 := (262144 - r2) / 2
          (∑ α : Fin 4, ∑ s0 : Fin 4,
            (flag (pairOf ((r.val + (rB i).val) / 262144) ((2 * r.val) / 262144) = (α, s0)) +
             flag (T0 < 22272 ∧ pairOf ((r.val + (rB i).val) / 262144 + 1) ((2 * r.val) / 262144 + if T1 ≤ T0 then 1 else 0) = (α, s0)) +
             flag (T1 < 22272 ∧ pairOf ((r.val + (rB i).val) / 262144 + if T0 ≤ T1 then 1 else 0) ((2 * r.val) / 262144 + 1) = (α, s0)))) =
          1 + flag (T0 < 22272) + flag (T1 < 22272) := by
        intro r
        have h1 : ∀ (P : Prop) (p0 : Fin 4 × Fin 4),
            (∑ α : Fin 4, ∑ s0 : Fin 4, flag (P ∧ p0 = (α, s0))) = flag P := fun P p0 => by
          rw [← Fintype.sum_prod_type', Finset.sum_eq_single p0]
          · by_cases hP : P <;> simp [flag, hP]
          · intro p _ hp; rw [flag_false (fun h => hp h.2.symm)]
          · intro h; exact absurd (Finset.mem_univ p0) h
        have h1t : ∀ (p0 : Fin 4 × Fin 4),
            (∑ α : Fin 4, ∑ s0 : Fin 4, flag (p0 = (α, s0))) = 1 := fun p0 => by
          rw [← Fintype.sum_prod_type', Finset.sum_eq_single p0]
          · rw [flag_true rfl]
          · intro p _ hp; rw [flag_false (fun h => hp h.symm)]
          · intro h; exact absurd (Finset.mem_univ p0) h
        simp only [Finset.sum_add_distrib, h1t, h1]
      simp_rw [hsum_eq, Finset.expect_add_distrib, Fintype.expect_const]
      have hE0 : (𝔼 r : Fin 262144, flag (262144 - (r.val + (rB i).val) % 262144 < 22272)) ≤ 87 / 1024 := by
        have hle : (𝔼 r : Fin 262144, flag (262144 - (r.val + (rB i).val) % 262144 < 22272)) ≤
            𝔼 r : Fin 262144, flag (239872 ≤ (r.val + (rB i).val) % 262144) :=
          Finset.expect_le_expect fun r _ => monoFlag (by
            have hlt : (r.val + (rB i).val) % 262144 < 262144 := Nat.mod_lt _ (by decide); omega)
        refine hle.trans (le_of_eq ?_)
        rw [Fintype.expect_equiv (Equiv.addRight (rB i)) _ (fun r : Fin 262144 => flag (239872 ≤ r.val))
          (fun r => by simp only [Equiv.coe_addRight, Fin.val_add])]
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
        have hcard : (∑ r : Fin 262144, flag (239872 ≤ r.val)) = 22272 := by
          have h1 : (∑ r : Fin 262144, flag (239872 ≤ r.val)) =
              ((Finset.univ.filter (fun r : Fin 262144 => 239872 ≤ r.val)).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun r _ => by unfold flag; split <;> simp
          rw [h1]
          have h2 : (Finset.univ.filter (fun r : Fin 262144 => 239872 ≤ r.val)).card = 22272 := by
            have hbij : (Finset.univ.filter (fun r : Fin 262144 => 239872 ≤ r.val)) =
                (Finset.univ : Finset (Fin 22272)).image (fun k => ⟨239872 + k.val, by have := k.isLt; omega⟩) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun hr => ⟨⟨r.val - 239872, by have := r.isLt; omega⟩, Fin.ext (by dsimp only; omega)⟩,
                fun ⟨k, hk⟩ => by have hkv := congrArg Fin.val hk; dsimp only at hkv; omega⟩
            rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
              have hkv := congrArg Fin.val h; dsimp only at hkv; omega)), Finset.card_univ, Fintype.card_fin]
          exact_mod_cast h2
        rw [hcard]; norm_num
      have hE1 : (𝔼 r : Fin 262144, flag ((262144 - (2 * r.val) % 262144) / 2 < 22272)) ≤ 174 / 1024 := by
        have hle : (𝔼 r : Fin 262144, flag ((262144 - (2 * r.val) % 262144) / 2 < 22272)) ≤
            𝔼 r : Fin 262144, flag (108800 ≤ r.val % 131072) :=
          Finset.expect_le_expect fun r _ => monoFlag (by
            have hr := r.isLt; by_cases h : r.val < 131072 <;> omega)
        refine hle.trans (le_of_eq ?_)
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
        have hcard : (∑ r : Fin 262144, flag (108800 ≤ r.val % 131072)) = 44544 := by
          have h1 : (∑ r : Fin 262144, flag (108800 ≤ r.val % 131072)) =
              ((Finset.univ.filter (fun r : Fin 262144 => 108800 ≤ r.val % 131072)).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun r _ => by unfold flag; split <;> simp
          rw [h1]
          have h2 : (Finset.univ.filter (fun r : Fin 262144 => 108800 ≤ r.val % 131072)).card = 44544 := by
            have hbij : (Finset.univ.filter (fun r : Fin 262144 => 108800 ≤ r.val % 131072)) =
                (Finset.univ : Finset (Fin 2 × Fin 22272)).image
                  (fun p => ⟨p.1.val * 131072 + 108800 + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hr; have hrl := r.isLt
                exact ⟨(⟨r.val / 131072, by omega⟩, ⟨r.val % 131072 - 108800, by omega⟩), Fin.ext (by dsimp only; omega)⟩
              · rintro ⟨⟨b0, k⟩, hk⟩; have hb0 := b0.isLt; have hk0 := k.isLt
                have hkv := congrArg Fin.val hk; dsimp only at hkv; omega
            rw [hbij, Finset.card_image_of_injective _ (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
              have hkv := congrArg Fin.val h; dsimp only at hkv
              have := a1.isLt; have := a2.isLt; have := b1.isLt; have := b2.isLt
              exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))),
              Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          exact_mod_cast h2
        rw [hcard]; norm_num
      linarith
    -- Shift `yOf i α = qB i + α - 1`
    let yOf (i : Suffix) (α : Fin 4) : Fin 16384 := qB i + ⟨α.val, by have := α.isLt; omega⟩ - 1
    -- Express `∑ z0, μ i z0 * chi ξ z0` via `wtOf` and `wordM3Vec`
    have hwalsh : ∀ i (ξ : Fin 7 × Bool → ZMod 2),
        (∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0) =
        ∑ α : Fin 4, ∑ s0 : Fin 4, wtOf i α s0 * wordM3Vec 7 (yOf i α).val (fun r => pack2 (fun b => ξ (r, b))) s0 := by
      intro i ξ
      have hsw : (∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0) =
          𝔼 yi : Word, ∑ z0 : Fin 7 × Bool → ZMod 2, cnt i yi z0 * chi ξ z0 := by
        simp only [μ, Finset.expect_mul]
        rw [← Finset.expect_sum_comm]
      rw [hsw]
      have hpt : ∀ yi : Word,
          (∑ z0 : Fin 7 × Bool → ZMod 2, cnt i yi z0 * chi ξ z0) =
          let u1 := -(yi.val : ℤ) - ((v.get R z b i).val : ℤ)
          let u2 := -(yi.val : ℤ) - (yi.val : ℤ)
          let T0 := 262144 - (rWord u1).val
          let T1 := (262144 - (rWord u2).val) / 2
          chi ξ (fun p => wordTag (qWord u1) p.1 p.2 + wordTag (qWord u2) p.1 p.2) +
          flag (T0 < 22272) * chi ξ (fun p => wordTag (qWord u1 + 1) p.1 p.2 +
            wordTag (qWord u2 + (if T1 ≤ T0 then 1 else 0)) p.1 p.2) +
          flag (T1 < 22272) * chi ξ (fun p => wordTag (qWord u1 + (if T0 ≤ T1 then 1 else 0)) p.1 p.2 +
            wordTag (qWord u2 + 1) p.1 p.2) := by
        intro yi
        have h1 : ∀ (P : Prop) (z1 : Fin 7 × Bool → ZMod 2),
            (∑ z0 : Fin 7 × Bool → ZMod 2, flag (P ∧ z0 = z1) * chi ξ z0) = flag P * chi ξ z1 := fun P z1 => by
          rw [Finset.sum_eq_single z1]
          · by_cases hP : P <;> simp [flag, hP]
          · intro z0 _ hz0; rw [flag_false (fun h => hz0 h.2), zero_mul]
          · intro h; exact absurd (Finset.mem_univ z1) h
        have h1t : ∀ (z1 : Fin 7 × Bool → ZMod 2),
            (∑ z0 : Fin 7 × Bool → ZMod 2, flag (z0 = z1) * chi ξ z0) = chi ξ z1 := fun z1 => by
          rw [Finset.sum_eq_single z1]
          · rw [flag_true rfl, one_mul]
          · intro z0 _ hz0; rw [flag_false hz0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ z1) h
        simp only [cnt, add_mul, Finset.sum_add_distrib, h1t, h1]
      simp_rw [hpt]
      -- Change variables `yi` via `qrEquiv cHalf : Word ≃ Fin 16384 × Fin 262144`!
      have hdecomp_u : ∀ yi : Word,
          let q := (qrEquiv cHalf yi).1
          let r := (qrEquiv cHalf yi).2
          qWord (-(yi.val : ℤ) - ((v.get R z b i).val : ℤ)) =
            q + qB i + ⟨(r.val + (rB i).val) / 262144, by have := r.isLt; have := (rB i).isLt; omega⟩ ∧
          (rWord (-(yi.val : ℤ) - ((v.get R z b i).val : ℤ))).val = (r.val + (rB i).val) % 262144 ∧
          qWord (-(yi.val : ℤ) - (yi.val : ℤ)) =
            2 * q + ⟨(2 * r.val) / 262144, by have := r.isLt; omega⟩ ∧
          (rWord (-(yi.val : ℤ) - (yi.val : ℤ))).val = (2 * r.val) % 262144 := by
        intro yi
        have hd_y := word_decomp (-(yi.val : ℤ) - cHalf)
        have hd_b := word_decomp (-((v.get R z b i).val : ℤ) - cHalf)
        have hq_y : qWord (-(yi.val : ℤ) - cHalf) = (qrEquiv cHalf yi).1 := rfl
        have hr_y : rWord (-(yi.val : ℤ) - cHalf) = (qrEquiv cHalf yi).2 := rfl
        have hsum1 : (-(yi.val : ℤ) - ((v.get R z b i).val : ℤ) + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
            (262144 * (((qrEquiv cHalf yi).1.val : ℤ) + (qB i).val) +
             (((qrEquiv cHalf yi).2.val : ℤ) + (rB i).val)) % (2 ^ 32 : ℤ) := by
          have h1 : -(yi.val : ℤ) - ((v.get R z b i).val : ℤ) + 262144 * 10922 + 131072 =
              (-(yi.val : ℤ) - cHalf + 262144 * 10922 + 131072) +
              (-((v.get R z b i).val : ℤ) - cHalf + 262144 * 10922 + 131072) := by unfold cHalf; ring
          rw [h1, Int.add_emod, hd_y, hd_b, hq_y, hr_y]
          congr 1; unfold qB rB; ring
        have hsum2 : (-(yi.val : ℤ) - (yi.val : ℤ) + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
            (262144 * (2 * ((qrEquiv cHalf yi).1.val : ℤ)) + 2 * ((qrEquiv cHalf yi).2.val : ℤ)) % (2 ^ 32 : ℤ) := by
          have h2 : -(yi.val : ℤ) - (yi.val : ℤ) + 262144 * 10922 + 131072 =
              (-(yi.val : ℤ) - cHalf + 262144 * 10922 + 131072) +
              (-(yi.val : ℤ) - cHalf + 262144 * 10922 + 131072) := by unfold cHalf; ring
          rw [h2, Int.add_emod, hd_y, hq_y, hr_y]
          congr 1; ring
        have hqr1 := qr_of_linear (Q := (qrEquiv cHalf yi).1.val + (qB i).val)
          (R := (qrEquiv cHalf yi).2.val + (rB i).val) (by simpa only [Nat.cast_add] using hsum1)
        have hqr2 := qr_of_linear (Q := 2 * (qrEquiv cHalf yi).1.val)
          (R := 2 * (qrEquiv cHalf yi).2.val) (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsum2)
        refine ⟨Fin.ext ?_, hqr1.2, Fin.ext ?_, hqr2.2⟩
        · rw [hqr1.1]; simp only [Fin.val_add, Nat.mod_add_mod]
        · rw [hqr2.1]; simp only [Fin.val_add, Fin.val_mul, show (2 : Fin 16384).val = 2 from rfl, Nat.mod_add_mod]
      have hpair_eq : ∀ (d1 d2 : ℕ) (hd1 : d1 ≤ 2) (hd2 : d2 ≤ 2),
          (𝔼 q : Fin 16384, chi ξ (fun p =>
            wordTag (q + qB i + ⟨d1, by omega⟩) p.1 p.2 + wordTag (2 * q + ⟨d2, by omega⟩) p.1 p.2)) =
          wordM3Vec 7 (yOf i (pairOf d1 d2).1).val (fun r => pack2 (fun b => ξ (r, b))) (pairOf d1 d2).2 := by
        intro d1 d2 hd1 hd2
        by_cases h2 : d2 < 2
        · have hrew_y : qB i + ⟨d1, by omega⟩ = yOf i (pairOf d1 d2).1 + ⟨(pairOf d1 d2).2.val / 2, by omega⟩ := by
            simp only [pairOf, h2, ↓reduceDIte, yOf]
            apply Fin.ext; simp only [Fin.val_add, Fin.val_sub, Fin.val_one]; have := (qB i).isLt; omega
          have hrew_s : (⟨d2, by omega⟩ : Fin 16384) = ⟨(pairOf d1 d2).2.val % 2, by omega⟩ := by
            simp only [pairOf, h2, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
          rw [← word_M3_walsh_eq]
          refine Finset.expect_congr rfl fun q _ => ?_
          rw [add_assoc, hrew_y, ← add_assoc, hrew_s]
        · have hd2eq : d2 = 2 := by omega
          subst hd2eq
          have hsh := Fintype.expect_equiv (Equiv.addRight (1 : Fin 16384))
            (fun q : Fin 16384 => chi ξ (fun p =>
              wordTag (q + qB i + ⟨d1, by omega⟩) p.1 p.2 + wordTag (2 * q + ⟨2, by decide⟩) p.1 p.2))
            (fun u : Fin 16384 => chi ξ (fun p =>
              wordTag (u + yOf i (pairOf d1 2).1 + ⟨(pairOf d1 2).2.val / 2, by have := (pairOf d1 2).2.isLt; omega⟩) p.1 p.2 +
              wordTag (2 * u + ⟨(pairOf d1 2).2.val % 2, by have := (pairOf d1 2).2.isLt; omega⟩) p.1 p.2))
            (fun q => by
              simp only [Equiv.coe_addRight, pairOf, show ¬(2 < 2) by decide, ↓reduceDIte, yOf]
              have hA : q + qB i + ⟨d1, by omega⟩ = q + 1 + (qB i + ⟨d1 % 4, by omega⟩ - 1) + ⟨0, by decide⟩ := by
                apply Fin.ext; simp only [Fin.val_add, Fin.val_sub, Fin.val_one]; have := q.isLt; have := (qB i).isLt; omega
              have hB : 2 * q + ⟨2, by decide⟩ = 2 * (q + 1) + ⟨0, by decide⟩ := by
                apply Fin.ext; simp only [Fin.val_add, Fin.val_mul, Fin.val_one, show (2 : Fin 16384).val = 2 from rfl]
                have := q.isLt; omega
              rw [hA, hB]; simp only [Fin.val_zero, Nat.zero_div, Nat.zero_mod])
          rw [hsh, word_M3_walsh_eq]
      have heqv := Fintype.expect_equiv (qrEquiv cHalf)
        (fun yi : Word =>
          let u1 := -(yi.val : ℤ) - ((v.get R z b i).val : ℤ)
          let u2 := -(yi.val : ℤ) - (yi.val : ℤ)
          let T0 := 262144 - (rWord u1).val
          let T1 := (262144 - (rWord u2).val) / 2
          chi ξ (fun p => wordTag (qWord u1) p.1 p.2 + wordTag (qWord u2) p.1 p.2) +
          flag (T0 < 22272) * chi ξ (fun p => wordTag (qWord u1 + 1) p.1 p.2 +
            wordTag (qWord u2 + (if T1 ≤ T0 then 1 else 0)) p.1 p.2) +
          flag (T1 < 22272) * chi ξ (fun p => wordTag (qWord u1 + (if T0 ≤ T1 then 1 else 0)) p.1 p.2 +
            wordTag (qWord u2 + 1) p.1 p.2))
        (fun qr : Fin 16384 × Fin 262144 =>
          let c1 := (qr.2.val + (rB i).val) / 262144
          let r1 := (qr.2.val + (rB i).val) % 262144
          let c2 := (2 * qr.2.val) / 262144
          let r2 := (2 * qr.2.val) % 262144
          let T0 := 262144 - r1
          let T1 := (262144 - r2) / 2
          chi ξ (fun p => wordTag (qr.1 + qB i + ⟨c1, by have := qr.2.isLt; have := (rB i).isLt; omega⟩) p.1 p.2 +
                          wordTag (2 * qr.1 + ⟨c2, by have := qr.2.isLt; omega⟩) p.1 p.2) +
          flag (T0 < 22272) * chi ξ (fun p =>
            wordTag (qr.1 + qB i + ⟨c1 + 1, by have := qr.2.isLt; have := (rB i).isLt; omega⟩) p.1 p.2 +
            wordTag (2 * qr.1 + ⟨c2 + if T1 ≤ T0 then 1 else 0, by have := qr.2.isLt; split_ifs <;> omega⟩) p.1 p.2) +
          flag (T1 < 22272) * chi ξ (fun p =>
            wordTag (qr.1 + qB i + ⟨c1 + if T0 ≤ T1 then 1 else 0, by have := qr.2.isLt; have := (rB i).isLt; split_ifs <;> omega⟩) p.1 p.2 +
            wordTag (2 * qr.1 + ⟨c2 + 1, by have := qr.2.isLt; omega⟩) p.1 p.2))
        (fun yi => by
          rcases hdecomp_u yi with ⟨hq1, hr1, hq2, hr2⟩
          have hadd : ∀ (a : Fin 16384) (n m : ℕ) (hn : n < 16384) (hm : m < 16384) (hnm : n + m < 16384),
              a + ⟨n, hn⟩ + ⟨m, hm⟩ = a + ⟨n + m, hnm⟩ := fun a n m hn hm hnm => by
            apply Fin.ext; simp only [Fin.val_add]; omega
          have hadd1 : ∀ (a : Fin 16384) (n : ℕ) (hn : n < 16384) (h1 : n + 1 < 16384),
              a + ⟨n, hn⟩ + 1 = a + ⟨n + 1, h1⟩ := fun a n hn h1 => by
            rw [show (1 : Fin 16384) = ⟨1, by decide⟩ from rfl]; exact hadd a n 1 hn (by decide) h1
          have hadd_ite : ∀ (P : Prop) [Decidable P] (a : Fin 16384) (n : ℕ) (hn : n < 16384)
              (h2 : n + (if P then 1 else 0) < 16384),
              a + ⟨n, hn⟩ + (if P then 1 else 0) = a + ⟨n + (if P then 1 else 0), h2⟩ := by
            intro P _ a n hn h2; split_ifs with hP
            · exact hadd1 a n hn (by simpa only [hP, ↓reduceIte] using h2)
            · simp only [add_zero]
          dsimp only
          rw [hq1, hr1, hq2, hr2, hadd1, hadd_ite, hadd_ite, hadd1])
      rw [heqv, ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
      have hinner : ∀ r : Fin 262144,
          let c1 := (r.val + (rB i).val) / 262144
          let r1 := (r.val + (rB i).val) % 262144
          let c2 := (2 * r.val) / 262144
          let r2 := (2 * r.val) % 262144
          let T0 := 262144 - r1
          let T1 := (262144 - r2) / 2
          (𝔼 q : Fin 16384,
            (chi ξ (fun p => wordTag (q + qB i + ⟨c1, by have := r.isLt; have := (rB i).isLt; omega⟩) p.1 p.2 +
                            wordTag (2 * q + ⟨c2, by have := r.isLt; omega⟩) p.1 p.2) +
            flag (T0 < 22272) * chi ξ (fun p =>
              wordTag (q + qB i + ⟨c1 + 1, by have := r.isLt; have := (rB i).isLt; omega⟩) p.1 p.2 +
              wordTag (2 * q + ⟨c2 + if T1 ≤ T0 then 1 else 0, by have := r.isLt; split_ifs <;> omega⟩) p.1 p.2) +
            flag (T1 < 22272) * chi ξ (fun p =>
              wordTag (q + qB i + ⟨c1 + if T0 ≤ T1 then 1 else 0, by have := r.isLt; have := (rB i).isLt; split_ifs <;> omega⟩) p.1 p.2 +
              wordTag (2 * q + ⟨c2 + 1, by have := r.isLt; omega⟩) p.1 p.2))) =
          ∑ α : Fin 4, ∑ s0 : Fin 4,
            (flag (pairOf c1 c2 = (α, s0)) +
             flag (T0 < 22272 ∧ pairOf (c1 + 1) (c2 + if T1 ≤ T0 then 1 else 0) = (α, s0)) +
             flag (T1 < 22272 ∧ pairOf (c1 + if T0 ≤ T1 then 1 else 0) (c2 + 1) = (α, s0))) *
            wordM3Vec 7 (yOf i α).val (fun r' => pack2 (fun b => ξ (r', b))) s0 := by
        intro r
        simp only [Finset.expect_add_distrib, ← Finset.mul_expect]
        have hr := r.isLt; have hrb := (rB i).isLt
        rw [hpair_eq _ _ (by omega) (by omega),
            hpair_eq _ _ (by omega) (by split_ifs <;> omega),
            hpair_eq _ _ (by split_ifs <;> omega) (by omega)]
        have hpick : ∀ (P : Prop) (p0 : Fin 4 × Fin 4) (F : Fin 4 × Fin 4 → ℝ),
            flag P * F p0 = ∑ α : Fin 4, ∑ s0 : Fin 4, flag (P ∧ p0 = (α, s0)) * F (α, s0) := fun P p0 F => by
          rw [← Fintype.sum_prod_type', Finset.sum_eq_single p0]
          · by_cases hP : P <;> simp [flag, hP]
          · intro p _ hp; rw [flag_false (fun h => hp h.2.symm), zero_mul]
          · intro h; exact absurd (Finset.mem_univ p0) h
        have hpickt : ∀ (p0 : Fin 4 × Fin 4) (F : Fin 4 × Fin 4 → ℝ),
            F p0 = ∑ α : Fin 4, ∑ s0 : Fin 4, flag (p0 = (α, s0)) * F (α, s0) := fun p0 F => by
          rw [← Fintype.sum_prod_type', Finset.sum_eq_single p0]
          · rw [flag_true rfl, one_mul]
          · intro p _ hp; rw [flag_false (fun h => hp h.symm), zero_mul]
          · intro h; exact absurd (Finset.mem_univ p0) h
        let G : Fin 4 × Fin 4 → ℝ := fun p => wordM3Vec 7 (yOf i p.1).val (fun r' => pack2 (fun b => ξ (r', b))) p.2
        change G (pairOf _ _) + flag _ * G (pairOf _ _) + flag _ * G (pairOf _ _) =
          ∑ α : Fin 4, ∑ s0 : Fin 4, _ * G (α, s0)
        rw [hpickt _ G, hpick _ _ G, hpick _ _ G]
        simp only [← Finset.sum_add_distrib, ← add_mul]
      simp_rw [hinner]
      simp only [Finset.expect_sum_comm, ← Finset.expect_mul]
      rfl
    -- Apply triangle inequality on `|∑ z0, μ i z0 * chi (ξ i) z0|` and pass to `chain2221_subspace_lf_bound`
    let M0 (i : Suffix) (α : Fin 4) (x : blk2221Type 0 → ZMod 2) : Fin 4 → Fin 4 → ℝ :=
      M3Step2 ((yOf i α).val % 4) (((yOf i α).val / 4) % 4) x
    let M1 (i : Suffix) (α : Fin 4) (x : blk2221Type 1 → ZMod 2) : Fin 4 → Fin 4 → ℝ :=
      M3Step2 (((yOf i α).val / 16) % 4) (((yOf i α).val / 64) % 4) x
    let M2 (i : Suffix) (α : Fin 4) (x : blk2221Type 2 → ZMod 2) : Fin 4 → Fin 4 → ℝ :=
      M3Step2 (((yOf i α).val / 256) % 4) (((yOf i α).val / 1024) % 4) x
    let M3 (i : Suffix) (α : Fin 4) (x : blk2221Type 3 → ZMod 2) : Fin 4 → ℝ :=
      M3End1 (((yOf i α).val / 4096) % 4) x
    have htri : ∀ i (ξ : Suffix → (Fin 7 × Bool → ZMod 2)),
        |∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi (ξ i) z0| ≤
        ∑ α : Fin 4, ∑ s0 : Fin 4, wtOf i α s0 *
          ∑ s1 : Fin 4, |M0 i α (split2221Equiv ξ (i, 0)) s0 s1| *
            ∑ s2 : Fin 4, |M1 i α (split2221Equiv ξ (i, 1)) s1 s2| *
              ∑ s3 : Fin 4, |M2 i α (split2221Equiv ξ (i, 2)) s2 s3| * |M3 i α (split2221Equiv ξ (i, 3)) s3| := by
      intro i ξ
      rw [hwalsh i (ξ i)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s0 _ => ?_)
      rw [abs_mul, abs_of_nonneg (hwt_nn i α s0)]
      refine mul_le_mul_of_nonneg_left ?_ (hwt_nn i α s0)
      rw [wordM3Vec_factor]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s1 _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s2 _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s3 _ => ?_)
      rw [abs_mul]; rfl
    have hstep1 :
        (1 / (2 ^ Module.finrank (ZMod 2) W : ℝ)) *
          ∑ ξ ∈ subFinset W, ∏ i : Suffix, |∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi (ξ i) z0| ≤
        (1 / (2 ^ Module.finrank (ZMod 2) W : ℝ)) *
          ∑ ξ ∈ subFinset W, ∏ i : Suffix,
            (∑ α : Fin 4, ∑ s0 : Fin 4, wtOf i α s0 *
              ∑ s1 : Fin 4, |M0 i α (split2221Equiv ξ (i, 0)) s0 s1| *
                ∑ s2 : Fin 4, |M1 i α (split2221Equiv ξ (i, 1)) s1 s2| *
                  ∑ s3 : Fin 4, |M2 i α (split2221Equiv ξ (i, 2)) s2 s3| * |M3 i α (split2221Equiv ξ (i, 3)) s3|) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun ξ _ => Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => htri i ξ)
        (by positivity)
    refine hstep1.trans ?_
    let W' := W.map split2221Equiv.toLinearMap
    have hdimW' : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) W' :=
      (split2221Equiv.submoduleMap W).finrank_eq
    have himg : subFinset W' = (subFinset W).image split2221Equiv := by
      ext η
      simp only [W', mem_subFinset, Finset.mem_image, Submodule.mem_map, LinearEquiv.coe_coe]
    have hsumW' :
        (∑ ξ ∈ subFinset W, ∏ i : Suffix,
          (∑ α : Fin 4, ∑ s0 : Fin 4, wtOf i α s0 *
            ∑ s1 : Fin 4, |M0 i α (split2221Equiv ξ (i, 0)) s0 s1| *
              ∑ s2 : Fin 4, |M1 i α (split2221Equiv ξ (i, 1)) s1 s2| *
                ∑ s3 : Fin 4, |M2 i α (split2221Equiv ξ (i, 2)) s2 s3| * |M3 i α (split2221Equiv ξ (i, 3)) s3|)) =
        ∑ η ∈ subFinset W', ∏ i : Suffix,
          (∑ α : Fin 4, ∑ s0 : Fin 4, wtOf i α s0 *
            ∑ s1 : Fin 4, |M0 i α (η (i, 0)) s0 s1| *
              ∑ s2 : Fin 4, |M1 i α (η (i, 1)) s1 s2| *
                ∑ s3 : Fin 4, |M2 i α (η (i, 2)) s2 s3| * |M3 i α (η (i, 3)) s3|) := by
      rw [himg, Finset.sum_image (fun _ _ _ _ h => split2221Equiv.injective h)]
    rw [hdimW', hsumW']
    have hcb := chain2221_subspace_lf_bound W' wtOf hwt_nn M0 M1 M2 M3
      (B := 4 / 5) (Cstep := 120 / 100) (Cend := 1) (mass := 1285 / 1024)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hwt_mass
      (fun i α s =>
        (lfFactor_congr_equiv (Equiv.cast (rfl : (Fin 2 × Bool) = blk2221Type 0)) (4 / 5)
          (fun x => ∑ s', |M0 i α x s s'|) (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans_le
          (lfFactor_M3Step2_le ⟨(yOf i α).val % 4, Nat.mod_lt _ (by decide)⟩
            ⟨((yOf i α).val / 4) % 4, Nat.mod_lt _ (by decide)⟩ s))
      (fun i α s =>
        (lfFactor_congr_equiv (Equiv.cast (rfl : (Fin 2 × Bool) = blk2221Type 1)) (4 / 5)
          (fun x => ∑ s', |M1 i α x s s'|) (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans_le
          (lfFactor_M3Step2_le ⟨((yOf i α).val / 16) % 4, Nat.mod_lt _ (by decide)⟩
            ⟨((yOf i α).val / 64) % 4, Nat.mod_lt _ (by decide)⟩ s))
      (fun i α s =>
        (lfFactor_congr_equiv (Equiv.cast (rfl : (Fin 2 × Bool) = blk2221Type 2)) (4 / 5)
          (fun x => ∑ s', |M2 i α x s s'|) (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans_le
          (lfFactor_M3Step2_le ⟨((yOf i α).val / 256) % 4, Nat.mod_lt _ (by decide)⟩
            ⟨((yOf i α).val / 1024) % 4, Nat.mod_lt _ (by decide)⟩ s))
      (fun i α s =>
        (lfFactor_congr_equiv (Equiv.cast (rfl : (Fin 1 × Bool) = blk2221Type 3)) (4 / 5)
          (fun x => |M3 i α x s|) (fun _ => abs_nonneg _)).trans_le
          (lfFactor_M3End1_le ⟨((yOf i α).val / 4096) % 4, Nat.mod_lt _ (by decide)⟩ s))
    refine hcb.trans ?_
    have hpow : (4 / 5 : ℝ) ^ Module.finrank (ZMod 2) W' ≤ (4 / 5 : ℝ) ^ (5516 - w.card) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hdimW' ▸ hdimW)
    simpa only [mul_one] using mul_le_mul_of_nonneg_right hpow (by positivity)

/-- `r = 3` (no loop): `s = {(a, b1), (a, b2), (a, b3)}` with `b1, b2, b3 < a` distinct. -/
theorem branch_r3 {ρ : Type} [Fintype ρ] [Nonempty ρ]
    (v : Exposure.Trace ρ) (a b1 b2 b3 : ℕ) (w : Finset Op)
    (hb1 : b1 < a) (hb2 : b2 < a) (hb3 : b3 < a)
    (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3)
    (hw : orderedEdges w) (he : ∀ p ∈ w, p.1 < a) (ha : Seam.ready v a) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧
      edgesum {(a, b1), (a, b2), (a, b3)} (v.get R z) ∈ Grouped.targets w (v.get R z))) ≤
      2 ^ 10 * Real.sqrt ((4 / 5 : ℝ) ^ (5516 - w.card) *
        ((1285 / 1024 : ℝ) * (135 / 100 : ℝ) ^ 3) ^ 394) := by
  have he12 : (a, b1) ≠ (a, b2) := fun h => h12 (congrArg Prod.snd h)
  have he13 : (a, b1) ≠ (a, b3) := fun h => h13 (congrArg Prod.snd h)
  have he23 : (a, b2) ≠ (a, b3) := fun h => h23 (congrArg Prod.snd h)
  let P : RingTape → ρ → Space → Prop :=
    fun R z x => label x (v.get R z b1) + label x (v.get R z b2) + label x (v.get R z b3) ∈ Grouped.targets w (v.get R z)
  let cov (v1 v2 v3 : Space) (i : Suffix) (yi : Word) (z0 : Fin 7 × Bool → ZMod 2) : Prop :=
    let u1 := -(yi.val : ℤ) - ((v1 i).val : ℤ)
    let u2 := -(yi.val : ℤ) - ((v2 i).val : ℤ)
    let u3 := -(yi.val : ℤ) - ((v3 i).val : ℤ)
    let T1 := 262144 - (rWord u1).val
    let T2 := 262144 - (rWord u2).val
    let T3 := 262144 - (rWord u3).val
    (z0 = fun p => wordTag (qWord u1) p.1 p.2 + wordTag (qWord u2) p.1 p.2 + wordTag (qWord u3) p.1 p.2) ∨
    (T1 < 22272 ∧ z0 = fun p => wordTag (qWord u1 + 1) p.1 p.2 +
      wordTag (qWord u2 + (if T2 ≤ T1 then 1 else 0)) p.1 p.2 +
      wordTag (qWord u3 + (if T3 ≤ T1 then 1 else 0)) p.1 p.2) ∨
    (T2 < 22272 ∧ z0 = fun p => wordTag (qWord u1 + (if T1 ≤ T2 then 1 else 0)) p.1 p.2 +
      wordTag (qWord u2 + 1) p.1 p.2 +
      wordTag (qWord u3 + (if T3 ≤ T2 then 1 else 0)) p.1 p.2) ∨
    (T3 < 22272 ∧ z0 = fun p => wordTag (qWord u1 + (if T1 ≤ T3 then 1 else 0)) p.1 p.2 +
      wordTag (qWord u2 + (if T2 ≤ T3 then 1 else 0)) p.1 p.2 +
      wordTag (qWord u3 + 1) p.1 p.2)
  let Q : RingTape → ρ → Space → Prop :=
    fun R z y => ∃ m ∈ Grouped.targets w (v.get R z),
      ∀ i : Suffix, cov (v.get R z b1) (v.get R z b2) (v.get R z b3) i (y i) (flatMarks m i)
  have hrew : ∀ R z, flag (v.ok R z a ∧ edgesum {(a, b1), (a, b2), (a, b3)} (v.get R z) ∈ Grouped.targets w (v.get R z)) =
      flag (v.ok R z a ∧ P R z (v.get R z a)) := fun R z => by
    have hsum : edgesum {(a, b1), (a, b2), (a, b3)} (v.get R z) =
        label (v.get R z a) (v.get R z b1) + label (v.get R z a) (v.get R z b2) + label (v.get R z a) (v.get R z b3) := by
      unfold edgesum
      rw [Finset.sum_insert (by simp [he12, he13]), Finset.sum_pair he23, add_assoc]
    simp only [P, hsum]
  simp_rw [hrew]
  refine blur_cs_single v a ha P Q ?_ ?_ (by positivity) ?_
  · intro R z z' x hlt hp
    unfold P at hp ⊢
    rw [← hlt b1 hb1, ← hlt b2 hb2, ← hlt b3 hb3, ← Grouped.same w a hw he _ _ hlt]
    exact hp
  · intro R z x hp d
    refine ⟨label x (v.get R z b1) + label x (v.get R z b2) + label x (v.get R z b3), hp, fun i => ?_⟩
    set y := x + widen d
    set u1 := -((y i).val : ℤ) - ((v.get R z b1 i).val : ℤ)
    set u2 := -((y i).val : ℤ) - ((v.get R z b2 i).val : ℤ)
    set u3 := -((y i).val : ℤ) - ((v.get R z b3 i).val : ℤ)
    have hdi : (d i).val < 22272 := (d i).isLt
    have htag : flatMarks (label x (v.get R z b1) + label x (v.get R z b2) + label x (v.get R z b3)) i =
        fun p => wordTag (qWord (u1 + (d i).val)) p.1 p.2 +
                 wordTag (qWord (u2 + (d i).val)) p.1 p.2 +
                 wordTag (qWord (u3 + (d i).val)) p.1 p.2 := by
      funext p
      have h1 := pair_sub_widen x (v.get R z b1) d i
      have h2 := pair_sub_widen x (v.get R z b2) d i
      have h3 := pair_sub_widen x (v.get R z b3) d i
      change Rectangle.tag (Rectangle.pair x (v.get R z b1) i) p.1 p.2 +
             Rectangle.tag (Rectangle.pair x (v.get R z b2) i) p.1 p.2 +
             Rectangle.tag (Rectangle.pair x (v.get R z b3) i) p.1 p.2 = _
      rw [tag_congr h1, tag_congr h2, tag_congr h3, tag_eq_wordTag, tag_eq_wordTag, tag_eq_wordTag]
      rfl
    rw [htag, qWord_add_small_eq u1 (by omega), qWord_add_small_eq u2 (by omega), qWord_add_small_eq u3 (by omega)]
    let T : Fin 3 → ℕ := fun j =>
      if j = 0 then 262144 - (rWord u1).val
      else if j = 1 then 262144 - (rWord u2).val
      else 262144 - (rWord u3).val
    have hT0 : T 0 = 262144 - (rWord u1).val := rfl
    have hT1 : T 1 = 262144 - (rWord u2).val := rfl
    have hT2 : T 2 = 262144 - (rWord u3).val := rfl
    dsimp only [cov]
    rcases monotone_jump_cover T hdi with hnone | ⟨j0, hj0, heqv⟩
    · left
      have h0 : ¬(262144 - (rWord u1).val ≤ (d i).val) := by have := hnone 0; rw [hT0] at this; omega
      have h1 : ¬(262144 - (rWord u2).val ≤ (d i).val) := by have := hnone 1; rw [hT1] at this; omega
      have h2 : ¬(262144 - (rWord u3).val ≤ (d i).val) := by have := hnone 2; rw [hT2] at this; omega
      simp only [h0, h1, h2, ↓reduceIte, add_zero]; rfl
    · fin_cases j0
      · right; left
        change T 0 < 22272 at hj0
        change ∀ j : Fin 3, T j ≤ (d i).val ↔ T j ≤ T 0 at heqv
        have h0 : 262144 - (rWord u1).val ≤ (d i).val := by have := (heqv 0).mpr le_rfl; rw [hT0] at this; exact this
        have h1 : (262144 - (rWord u2).val ≤ (d i).val) ↔ (262144 - (rWord u2).val ≤ 262144 - (rWord u1).val) := by
          have := heqv 1; rw [hT0, hT1] at this; exact this
        have h2 : (262144 - (rWord u3).val ≤ (d i).val) ↔ (262144 - (rWord u3).val ≤ 262144 - (rWord u1).val) := by
          have := heqv 2; rw [hT0, hT2] at this; exact this
        rw [hT0] at hj0
        refine ⟨hj0, ?_⟩; simp only [h0, h1, h2, ↓reduceIte]; rfl
      · right; right; left
        change T 1 < 22272 at hj0
        change ∀ j : Fin 3, T j ≤ (d i).val ↔ T j ≤ T 1 at heqv
        have h1 : 262144 - (rWord u2).val ≤ (d i).val := by have := (heqv 1).mpr le_rfl; rw [hT1] at this; exact this
        have h0 : (262144 - (rWord u1).val ≤ (d i).val) ↔ (262144 - (rWord u1).val ≤ 262144 - (rWord u2).val) := by
          have := heqv 0; rw [hT0, hT1] at this; exact this
        have h2 : (262144 - (rWord u3).val ≤ (d i).val) ↔ (262144 - (rWord u3).val ≤ 262144 - (rWord u2).val) := by
          have := heqv 2; rw [hT1, hT2] at this; exact this
        rw [hT1] at hj0
        refine ⟨hj0, ?_⟩; simp only [h0, h1, h2, ↓reduceIte]; rfl
      · right; right; right
        change T 2 < 22272 at hj0
        change ∀ j : Fin 3, T j ≤ (d i).val ↔ T j ≤ T 2 at heqv
        have h2 : 262144 - (rWord u3).val ≤ (d i).val := by have := (heqv 2).mpr le_rfl; rw [hT2] at this; exact this
        have h0 : (262144 - (rWord u1).val ≤ (d i).val) ↔ (262144 - (rWord u1).val ≤ 262144 - (rWord u3).val) := by
          have := heqv 0; rw [hT0, hT2] at this; exact this
        have h1 : (262144 - (rWord u2).val ≤ (d i).val) ↔ (262144 - (rWord u2).val ≤ 262144 - (rWord u3).val) := by
          have := heqv 1; rw [hT1, hT2] at this; exact this
        rw [hT2] at hj0
        refine ⟨hj0, ?_⟩; simp only [h0, h1, h2, ↓reduceIte]; rfl
  · intro R z
    let cnt (i : Suffix) (yi : Word) (z0 : Fin 7 × Bool → ZMod 2) : ℝ :=
      let u1 := -(yi.val : ℤ) - ((v.get R z b1 i).val : ℤ)
      let u2 := -(yi.val : ℤ) - ((v.get R z b2 i).val : ℤ)
      let u3 := -(yi.val : ℤ) - ((v.get R z b3 i).val : ℤ)
      let T1 := 262144 - (rWord u1).val
      let T2 := 262144 - (rWord u2).val
      let T3 := 262144 - (rWord u3).val
      flag (z0 = fun p => wordTag (qWord u1) p.1 p.2 + wordTag (qWord u2) p.1 p.2 + wordTag (qWord u3) p.1 p.2) +
      flag (T1 < 22272 ∧ z0 = fun p => wordTag (qWord u1 + 1) p.1 p.2 +
        wordTag (qWord u2 + (if T2 ≤ T1 then 1 else 0)) p.1 p.2 +
        wordTag (qWord u3 + (if T3 ≤ T1 then 1 else 0)) p.1 p.2) +
      flag (T2 < 22272 ∧ z0 = fun p => wordTag (qWord u1 + (if T1 ≤ T2 then 1 else 0)) p.1 p.2 +
        wordTag (qWord u2 + 1) p.1 p.2 +
        wordTag (qWord u3 + (if T3 ≤ T2 then 1 else 0)) p.1 p.2) +
      flag (T3 < 22272 ∧ z0 = fun p => wordTag (qWord u1 + (if T1 ≤ T3 then 1 else 0)) p.1 p.2 +
        wordTag (qWord u2 + (if T2 ≤ T3 then 1 else 0)) p.1 p.2 +
        wordTag (qWord u3 + 1) p.1 p.2)
    have hcov_le : ∀ i yi z0, flag (cov (v.get R z b1) (v.get R z b2) (v.get R z b3) i yi z0) ≤ cnt i yi z0 :=
      fun i yi z0 => by
        dsimp only [cov, cnt]
        refine (flag_union id).trans ?_
        rw [add_assoc, add_assoc]
        refine add_le_add le_rfl ((flag_union id).trans ?_)
        exact add_le_add le_rfl (flag_union id)
    have hsc := space_cover_le_targets w (v.get R z) (cov (v.get R z b1) (v.get R z b2) (v.get R z b3)) cnt
      (fun _ _ _ => add_nonneg (add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _)) (flag_nonneg _))
      hcov_le
    refine hsc.trans ?_
    let μ : Suffix → (Fin 7 × Bool → ZMod 2) → ℝ := fun i z0 => 𝔼 yi : Word, cnt i yi z0
    rcases targets_fourier_le w (v.get R z) μ
      (fun i z0 => Finset.expect_nonneg fun _ _ =>
        add_nonneg (add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _)) (flag_nonneg _))
      with ⟨W, hdimW, hfour⟩
    refine hfour.trans ?_
    -- Parametrize `yi` via `qrEquiv b1`: `u1 + C_off = 262144 * q + r`.
    -- `b1 - b2 = 262144 * dQ2 + dR2 (mod 2^32)`, `b1 - b3 = 262144 * dQ3 + dR3 (mod 2^32)`.
    let dQ2 (i : Suffix) : Fin 16384 :=
      ⟨(v.get R z b1 i - v.get R z b2 i : Word).val / 262144,
        by have := (v.get R z b1 i - v.get R z b2 i : Word).isLt; omega⟩
    let dR2 (i : Suffix) : Fin 262144 :=
      ⟨(v.get R z b1 i - v.get R z b2 i : Word).val % 262144, Nat.mod_lt _ (by decide)⟩
    let dQ3 (i : Suffix) : Fin 16384 :=
      ⟨(v.get R z b1 i - v.get R z b3 i : Word).val / 262144,
        by have := (v.get R z b1 i - v.get R z b3 i : Word).isLt; omega⟩
    let dR3 (i : Suffix) : Fin 262144 :=
      ⟨(v.get R z b1 i - v.get R z b3 i : Word).val % 262144, Nat.mod_lt _ (by decide)⟩
    -- Relative shifts `(Δ2, Δ3) ∈ {-1, 0, 1, 2}^2` encoded as `Fin 4 × Fin 4` (`α.1.val - 1, α.2.val - 1`), `s0 = 0`!
    let idxOf (j1 j2 j3 c2 c3 : ℕ) : Fin 4 × Fin 4 :=
      (⟨(c2 + j2 + 1 - j1) % 4, Nat.mod_lt _ (by decide)⟩,
       ⟨(c3 + j3 + 1 - j1) % 4, Nat.mod_lt _ (by decide)⟩)
    let wtOf (i : Suffix) (α : Fin 4 × Fin 4) (s0 : Fin 4) : ℝ :=
      if s0 ≠ 0 then 0 else
      𝔼 r : Fin 262144,
        let c2 := (r.val + (dR2 i).val) / 262144
        let r2 := (r.val + (dR2 i).val) % 262144
        let c3 := (r.val + (dR3 i).val) / 262144
        let r3 := (r.val + (dR3 i).val) % 262144
        let T1 := 262144 - r.val
        let T2 := 262144 - r2
        let T3 := 262144 - r3
        flag (idxOf 0 0 0 c2 c3 = α) +
        flag (T1 < 22272 ∧ idxOf 1 (if T2 ≤ T1 then 1 else 0) (if T3 ≤ T1 then 1 else 0) c2 c3 = α) +
        flag (T2 < 22272 ∧ idxOf (if T1 ≤ T2 then 1 else 0) 1 (if T3 ≤ T2 then 1 else 0) c2 c3 = α) +
        flag (T3 < 22272 ∧ idxOf (if T1 ≤ T3 then 1 else 0) (if T2 ≤ T3 then 1 else 0) 1 c2 c3 = α)
    have hwt_nn : ∀ i α s0, 0 ≤ wtOf i α s0 := fun i α s0 => by
      dsimp only [wtOf]; split_ifs
      · exact le_rfl
      · exact Finset.expect_nonneg fun _ _ =>
          add_nonneg (add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _)) (flag_nonneg _)
    have hcnt_shift : ∀ (dR : Fin 262144),
        (𝔼 r : Fin 262144, flag (262144 - (r.val + dR.val) % 262144 < 22272)) ≤ 87 / 1024 := fun dR => by
      have hle : (𝔼 r : Fin 262144, flag (262144 - (r.val + dR.val) % 262144 < 22272)) ≤
          𝔼 r : Fin 262144, flag (239872 ≤ (r.val + dR.val) % 262144) :=
        Finset.expect_le_expect fun r _ => monoFlag (by
          have hlt : (r.val + dR.val) % 262144 < 262144 := Nat.mod_lt _ (by decide); omega)
      refine hle.trans (le_of_eq ?_)
      rw [Fintype.expect_equiv (Equiv.addRight dR) _ (fun r : Fin 262144 => flag (239872 ≤ r.val))
        (fun r => by simp only [Equiv.coe_addRight, Fin.val_add])]
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      have hcard : (∑ r : Fin 262144, flag (239872 ≤ r.val)) = 22272 := by
        have h1 : (∑ r : Fin 262144, flag (239872 ≤ r.val)) =
            ((Finset.univ.filter (fun r : Fin 262144 => 239872 ≤ r.val)).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun r _ => by unfold flag; split <;> simp
        rw [h1]
        have h2 : (Finset.univ.filter (fun r : Fin 262144 => 239872 ≤ r.val)).card = 22272 := by
          have hbij : (Finset.univ.filter (fun r : Fin 262144 => 239872 ≤ r.val)) =
              (Finset.univ : Finset (Fin 22272)).image (fun k => ⟨239872 + k.val, by have := k.isLt; omega⟩) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun hr => ⟨⟨r.val - 239872, by have := r.isLt; omega⟩, Fin.ext (by dsimp only; omega)⟩,
              fun ⟨k, hk⟩ => by have hkv := congrArg Fin.val hk; dsimp only at hkv; omega⟩
          rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
            have hkv := congrArg Fin.val h; dsimp only at hkv; omega)), Finset.card_univ, Fintype.card_fin]
        exact_mod_cast h2
      rw [hcard]; norm_num
    have hwt_mass : ∀ i, ∑ α : Fin 4 × Fin 4, ∑ s0 : Fin 4, wtOf i α s0 ≤ 1285 / 1024 := by
      intro i
      have h0 : ∀ α : Fin 4 × Fin 4, ∑ s0 : Fin 4, wtOf i α s0 = wtOf i α 0 := fun α => by
        rw [Finset.sum_eq_single 0]
        · intro s0 _ hs0; simp [wtOf, hs0]
        · intro h; exact absurd (Finset.mem_univ 0) h
      simp only [h0, wtOf, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [← Finset.expect_sum_comm]
      have hsum_eq : ∀ r : Fin 262144,
          let c2 := (r.val + (dR2 i).val) / 262144
          let r2 := (r.val + (dR2 i).val) % 262144
          let c3 := (r.val + (dR3 i).val) / 262144
          let r3 := (r.val + (dR3 i).val) % 262144
          let T1 := 262144 - r.val
          let T2 := 262144 - r2
          let T3 := 262144 - r3
          (∑ α : Fin 4 × Fin 4,
            (flag (idxOf 0 0 0 c2 c3 = α) +
             flag (T1 < 22272 ∧ idxOf 1 (if T2 ≤ T1 then 1 else 0) (if T3 ≤ T1 then 1 else 0) c2 c3 = α) +
             flag (T2 < 22272 ∧ idxOf (if T1 ≤ T2 then 1 else 0) 1 (if T3 ≤ T2 then 1 else 0) c2 c3 = α) +
             flag (T3 < 22272 ∧ idxOf (if T1 ≤ T3 then 1 else 0) (if T2 ≤ T3 then 1 else 0) 1 c2 c3 = α))) =
          1 + flag (T1 < 22272) + flag (T2 < 22272) + flag (T3 < 22272) := by
        intro r
        have h1 : ∀ (P : Prop) (a0 : Fin 4 × Fin 4),
            (∑ α : Fin 4 × Fin 4, flag (P ∧ a0 = α)) = flag P := fun P a0 => by
          rw [Finset.sum_eq_single a0]
          · by_cases hP : P <;> simp [flag, hP]
          · intro α _ hα; rw [flag_false (fun h => hα h.2.symm)]
          · intro h; exact absurd (Finset.mem_univ a0) h
        have h1t : ∀ (a0 : Fin 4 × Fin 4), (∑ α : Fin 4 × Fin 4, flag (a0 = α)) = 1 := fun a0 => by
          rw [Finset.sum_eq_single a0]
          · rw [flag_true rfl]
          · intro α _ hα; rw [flag_false (fun h => hα h.symm)]
          · intro h; exact absurd (Finset.mem_univ a0) h
        simp only [Finset.sum_add_distrib, h1t, h1]
      simp_rw [hsum_eq, Finset.expect_add_distrib, Fintype.expect_const]
      have hE1 : (𝔼 r : Fin 262144, flag (262144 - r.val < 22272)) ≤ 87 / 1024 := by
        simpa only [Fin.val_zero, add_zero, Nat.mod_eq_of_lt (Fin.isLt _)] using hcnt_shift 0
      linarith [hE1, hcnt_shift (dR2 i), hcnt_shift (dR3 i)]
    let q2Of (i : Suffix) (α : Fin 4 × Fin 4) : Fin 16384 := dQ2 i + ⟨α.1.val, by have := α.1.isLt; omega⟩ - 1
    let q3Of (i : Suffix) (α : Fin 4 × Fin 4) : Fin 16384 := dQ3 i + ⟨α.2.val, by have := α.2.isLt; omega⟩ - 1
    have hwalsh : ∀ i (ξ : Fin 7 × Bool → ZMod 2),
        (∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0) =
        ∑ α : Fin 4 × Fin 4, ∑ s0 : Fin 4,
          wtOf i α s0 * wordMr3Vec 7 (q2Of i α).val (q3Of i α).val (fun r => pack2 (fun b => ξ (r, b))) s0 := by
      intro i ξ
      have hsw : (∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0) =
          𝔼 yi : Word, ∑ z0 : Fin 7 × Bool → ZMod 2, cnt i yi z0 * chi ξ z0 := by
        simp only [μ, Finset.expect_mul]; rw [← Finset.expect_sum_comm]
      rw [hsw]
      have hpt : ∀ yi : Word,
          (∑ z0 : Fin 7 × Bool → ZMod 2, cnt i yi z0 * chi ξ z0) =
          let u1 := -(yi.val : ℤ) - ((v.get R z b1 i).val : ℤ)
          let u2 := -(yi.val : ℤ) - ((v.get R z b2 i).val : ℤ)
          let u3 := -(yi.val : ℤ) - ((v.get R z b3 i).val : ℤ)
          let T1 := 262144 - (rWord u1).val
          let T2 := 262144 - (rWord u2).val
          let T3 := 262144 - (rWord u3).val
          chi ξ (fun p => wordTag (qWord u1) p.1 p.2 + wordTag (qWord u2) p.1 p.2 + wordTag (qWord u3) p.1 p.2) +
          flag (T1 < 22272) * chi ξ (fun p => wordTag (qWord u1 + 1) p.1 p.2 +
            wordTag (qWord u2 + (if T2 ≤ T1 then 1 else 0)) p.1 p.2 +
            wordTag (qWord u3 + (if T3 ≤ T1 then 1 else 0)) p.1 p.2) +
          flag (T2 < 22272) * chi ξ (fun p => wordTag (qWord u1 + (if T1 ≤ T2 then 1 else 0)) p.1 p.2 +
            wordTag (qWord u2 + 1) p.1 p.2 +
            wordTag (qWord u3 + (if T3 ≤ T2 then 1 else 0)) p.1 p.2) +
          flag (T3 < 22272) * chi ξ (fun p => wordTag (qWord u1 + (if T1 ≤ T3 then 1 else 0)) p.1 p.2 +
            wordTag (qWord u2 + (if T2 ≤ T3 then 1 else 0)) p.1 p.2 +
            wordTag (qWord u3 + 1) p.1 p.2) := by
        intro yi
        have h1 : ∀ (P : Prop) (z1 : Fin 7 × Bool → ZMod 2),
            (∑ z0 : Fin 7 × Bool → ZMod 2, flag (P ∧ z0 = z1) * chi ξ z0) = flag P * chi ξ z1 := fun P z1 => by
          rw [Finset.sum_eq_single z1]
          · by_cases hP : P <;> simp [flag, hP]
          · intro z0 _ hz0; rw [flag_false (fun h => hz0 h.2), zero_mul]
          · intro h; exact absurd (Finset.mem_univ z1) h
        have h1t : ∀ (z1 : Fin 7 × Bool → ZMod 2),
            (∑ z0 : Fin 7 × Bool → ZMod 2, flag (z0 = z1) * chi ξ z0) = chi ξ z1 := fun z1 => by
          rw [Finset.sum_eq_single z1]
          · rw [flag_true rfl, one_mul]
          · intro z0 _ hz0; rw [flag_false hz0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ z1) h
        simp only [cnt, add_mul, Finset.sum_add_distrib, h1t, h1]
      simp_rw [hpt]
      have hdecomp_u : ∀ yi : Word,
          let q := (qrEquiv ((v.get R z b1 i).val : ℤ) yi).1
          let r := (qrEquiv ((v.get R z b1 i).val : ℤ) yi).2
          qWord (-(yi.val : ℤ) - ((v.get R z b1 i).val : ℤ)) = q ∧
          (rWord (-(yi.val : ℤ) - ((v.get R z b1 i).val : ℤ))).val = r.val ∧
          qWord (-(yi.val : ℤ) - ((v.get R z b2 i).val : ℤ)) =
            q + dQ2 i + ⟨(r.val + (dR2 i).val) / 262144, by have := r.isLt; have := (dR2 i).isLt; omega⟩ ∧
          (rWord (-(yi.val : ℤ) - ((v.get R z b2 i).val : ℤ))).val = (r.val + (dR2 i).val) % 262144 ∧
          qWord (-(yi.val : ℤ) - ((v.get R z b3 i).val : ℤ)) =
            q + dQ3 i + ⟨(r.val + (dR3 i).val) / 262144, by have := r.isLt; have := (dR3 i).isLt; omega⟩ ∧
          (rWord (-(yi.val : ℤ) - ((v.get R z b3 i).val : ℤ))).val = (r.val + (dR3 i).val) % 262144 := by
        intro yi
        have hd1 := word_decomp (-(yi.val : ℤ) - ((v.get R z b1 i).val : ℤ))
        have hq1 : qWord (-(yi.val : ℤ) - ((v.get R z b1 i).val : ℤ)) = (qrEquiv ((v.get R z b1 i).val : ℤ) yi).1 := rfl
        have hr1 : rWord (-(yi.val : ℤ) - ((v.get R z b1 i).val : ℤ)) = (qrEquiv ((v.get R z b1 i).val : ℤ) yi).2 := rfl
        have hd_diff : ∀ (w2 : Word) (dQ : Fin 16384) (dR : Fin 262144),
            ((v.get R z b1 i).val : ℤ) - (w2.val : ℤ) ≡ 262144 * (dQ.val : ℤ) + (dR.val : ℤ) [ZMOD 2 ^ 32] →
            qWord (-(yi.val : ℤ) - (w2.val : ℤ)) =
              (qrEquiv ((v.get R z b1 i).val : ℤ) yi).1 + dQ +
              ⟨((qrEquiv ((v.get R z b1 i).val : ℤ) yi).2.val + dR.val) / 262144,
                by have := (qrEquiv ((v.get R z b1 i).val : ℤ) yi).2.isLt; have := dR.isLt; omega⟩ ∧
            (rWord (-(yi.val : ℤ) - (w2.val : ℤ))).val =
              ((qrEquiv ((v.get R z b1 i).val : ℤ) yi).2.val + dR.val) % 262144 := by
          intro w2 dQ dR hcon
          have hsum : (-(yi.val : ℤ) - (w2.val : ℤ) + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
              (262144 * (((qrEquiv ((v.get R z b1 i).val : ℤ) yi).1.val : ℤ) + dQ.val) +
               (((qrEquiv ((v.get R z b1 i).val : ℤ) yi).2.val : ℤ) + dR.val)) % (2 ^ 32 : ℤ) := by
            have h1 : -(yi.val : ℤ) - (w2.val : ℤ) + 262144 * 10922 + 131072 =
                (-(yi.val : ℤ) - ((v.get R z b1 i).val : ℤ) + 262144 * 10922 + 131072) +
                (((v.get R z b1 i).val : ℤ) - (w2.val : ℤ)) := by ring
            unfold Int.ModEq at hcon
            rw [h1, Int.add_emod, hd1, hcon, Int.add_emod_emod, hq1, hr1]
            congr 1; ring
          have hqr := qr_of_linear (Q := (qrEquiv ((v.get R z b1 i).val : ℤ) yi).1.val + dQ.val)
            (R := (qrEquiv ((v.get R z b1 i).val : ℤ) yi).2.val + dR.val) (by simpa only [Nat.cast_add] using hsum)
          refine ⟨Fin.ext ?_, hqr.2⟩
          rw [hqr.1]; simp only [Fin.val_add, Nat.mod_add_mod]
        have hcon2 : ((v.get R z b1 i).val : ℤ) - ((v.get R z b2 i).val : ℤ) ≡
            262144 * ((dQ2 i).val : ℤ) + ((dR2 i).val : ℤ) [ZMOD 2 ^ 32] :=
          word_sub_mod_qr (v.get R z b1 i) (v.get R z b2 i)
        have hcon3 : ((v.get R z b1 i).val : ℤ) - ((v.get R z b3 i).val : ℤ) ≡
            262144 * ((dQ3 i).val : ℤ) + ((dR3 i).val : ℤ) [ZMOD 2 ^ 32] :=
          word_sub_mod_qr (v.get R z b1 i) (v.get R z b3 i)
        have h2 := hd_diff (v.get R z b2 i) (dQ2 i) (dR2 i) hcon2
        have h3 := hd_diff (v.get R z b3 i) (dQ3 i) (dR3 i) hcon3
        exact ⟨rfl, rfl, h2.1, h2.2, h3.1, h3.2⟩
      have hshift_eq : ∀ (j1 j2 j3 c2 c3 : ℕ) (hj1 : j1 ≤ 1) (hj2 : j2 ≤ 1) (hj3 : j3 ≤ 1) (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1),
          (𝔼 q : Fin 16384, chi ξ (fun p =>
            wordTag (q + ⟨j1, by omega⟩) p.1 p.2 +
            wordTag (q + dQ2 i + ⟨c2 + j2, by omega⟩) p.1 p.2 +
            wordTag (q + dQ3 i + ⟨c3 + j3, by omega⟩) p.1 p.2)) =
          wordMr3Vec 7 (q2Of i (idxOf j1 j2 j3 c2 c3)).val (q3Of i (idxOf j1 j2 j3 c2 c3)).val
            (fun r => pack2 (fun b => ξ (r, b))) 0 := by
        intro j1 j2 j3 c2 c3 hj1 hj2 hj3 hc2 hc3
        have hsh := Fintype.expect_equiv (Equiv.addRight (⟨j1, by omega⟩ : Fin 16384))
          (fun q : Fin 16384 => chi ξ (fun p =>
            wordTag (q + ⟨j1, by omega⟩) p.1 p.2 +
            wordTag (q + dQ2 i + ⟨c2 + j2, by omega⟩) p.1 p.2 +
            wordTag (q + dQ3 i + ⟨c3 + j3, by omega⟩) p.1 p.2))
          (fun u : Fin 16384 => chi ξ (fun p =>
            wordTag u p.1 p.2 +
            wordTag (u + q2Of i (idxOf j1 j2 j3 c2 c3) + ⟨(0 : Fin 4).val / 2, by decide⟩) p.1 p.2 +
            wordTag (u + q3Of i (idxOf j1 j2 j3 c2 c3) + ⟨(0 : Fin 4).val % 2, by decide⟩) p.1 p.2))
          (fun q => by
            simp only [Equiv.coe_addRight, q2Of, q3Of, idxOf, Fin.val_zero, Nat.zero_div, Nat.zero_mod]
            have hshift_fin : ∀ (a b c : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1),
                (⟨b + c, by omega⟩ : Fin 16384) =
                (⟨a, by omega⟩ : Fin 16384) + (⟨(b + c + 1 - a) % 4, by omega⟩ : Fin 16384) - 1 := by
              intro a b c ha hb hc
              have h1 : (⟨b + c, by omega⟩ : Fin 16384) + 1 =
                  (⟨a, by omega⟩ : Fin 16384) + ⟨(b + c + 1 - a) % 4, by omega⟩ := by
                apply Fin.ext; simp only [Fin.val_add, Fin.val_one]; omega
              exact eq_sub_of_add_eq h1
            have hA : q + dQ2 i + ⟨c2 + j2, by omega⟩ =
                q + ⟨j1, by omega⟩ + (dQ2 i + ⟨(c2 + j2 + 1 - j1) % 4, by omega⟩ - 1) + ⟨0, by decide⟩ := by
              rw [hshift_fin j1 c2 j2 hj1 hc2 hj2, show (⟨0, by decide⟩ : Fin 16384) = 0 from rfl]; ring
            have hB : q + dQ3 i + ⟨c3 + j3, by omega⟩ =
                q + ⟨j1, by omega⟩ + (dQ3 i + ⟨(c3 + j3 + 1 - j1) % 4, by omega⟩ - 1) + ⟨0, by decide⟩ := by
              rw [hshift_fin j1 c3 j3 hj1 hc3 hj3, show (⟨0, by decide⟩ : Fin 16384) = 0 from rfl]; ring
            rw [hA, hB])
        rw [hsh, word_Mr3_walsh_eq]
      have heqv := Fintype.expect_equiv (qrEquiv ((v.get R z b1 i).val : ℤ))
        (fun yi : Word =>
          let u1 := -(yi.val : ℤ) - ((v.get R z b1 i).val : ℤ)
          let u2 := -(yi.val : ℤ) - ((v.get R z b2 i).val : ℤ)
          let u3 := -(yi.val : ℤ) - ((v.get R z b3 i).val : ℤ)
          let T1 := 262144 - (rWord u1).val
          let T2 := 262144 - (rWord u2).val
          let T3 := 262144 - (rWord u3).val
          chi ξ (fun p => wordTag (qWord u1) p.1 p.2 + wordTag (qWord u2) p.1 p.2 + wordTag (qWord u3) p.1 p.2) +
          flag (T1 < 22272) * chi ξ (fun p => wordTag (qWord u1 + 1) p.1 p.2 +
            wordTag (qWord u2 + (if T2 ≤ T1 then 1 else 0)) p.1 p.2 +
            wordTag (qWord u3 + (if T3 ≤ T1 then 1 else 0)) p.1 p.2) +
          flag (T2 < 22272) * chi ξ (fun p => wordTag (qWord u1 + (if T1 ≤ T2 then 1 else 0)) p.1 p.2 +
            wordTag (qWord u2 + 1) p.1 p.2 +
            wordTag (qWord u3 + (if T3 ≤ T2 then 1 else 0)) p.1 p.2) +
          flag (T3 < 22272) * chi ξ (fun p => wordTag (qWord u1 + (if T1 ≤ T3 then 1 else 0)) p.1 p.2 +
            wordTag (qWord u2 + (if T2 ≤ T3 then 1 else 0)) p.1 p.2 +
            wordTag (qWord u3 + 1) p.1 p.2))
        (fun qr : Fin 16384 × Fin 262144 =>
          let c2 := (qr.2.val + (dR2 i).val) / 262144
          let r2 := (qr.2.val + (dR2 i).val) % 262144
          let c3 := (qr.2.val + (dR3 i).val) / 262144
          let r3 := (qr.2.val + (dR3 i).val) % 262144
          let T1 := 262144 - qr.2.val
          let T2 := 262144 - r2
          let T3 := 262144 - r3
          chi ξ (fun p => wordTag qr.1 p.1 p.2 +
                          wordTag (qr.1 + dQ2 i + ⟨c2, by have := qr.2.isLt; have := (dR2 i).isLt; omega⟩) p.1 p.2 +
                          wordTag (qr.1 + dQ3 i + ⟨c3, by have := qr.2.isLt; have := (dR3 i).isLt; omega⟩) p.1 p.2) +
          flag (T1 < 22272) * chi ξ (fun p =>
            wordTag (qr.1 + ⟨1, by decide⟩) p.1 p.2 +
            wordTag (qr.1 + dQ2 i + ⟨c2 + if T2 ≤ T1 then 1 else 0, by have := qr.2.isLt; have := (dR2 i).isLt; split_ifs <;> omega⟩) p.1 p.2 +
            wordTag (qr.1 + dQ3 i + ⟨c3 + if T3 ≤ T1 then 1 else 0, by have := qr.2.isLt; have := (dR3 i).isLt; split_ifs <;> omega⟩) p.1 p.2) +
          flag (T2 < 22272) * chi ξ (fun p =>
            wordTag (qr.1 + ⟨if T1 ≤ T2 then 1 else 0, by split_ifs <;> decide⟩) p.1 p.2 +
            wordTag (qr.1 + dQ2 i + ⟨c2 + 1, by have := qr.2.isLt; have := (dR2 i).isLt; omega⟩) p.1 p.2 +
            wordTag (qr.1 + dQ3 i + ⟨c3 + if T3 ≤ T2 then 1 else 0, by have := qr.2.isLt; have := (dR3 i).isLt; split_ifs <;> omega⟩) p.1 p.2) +
          flag (T3 < 22272) * chi ξ (fun p =>
            wordTag (qr.1 + ⟨if T1 ≤ T3 then 1 else 0, by split_ifs <;> decide⟩) p.1 p.2 +
            wordTag (qr.1 + dQ2 i + ⟨c2 + if T2 ≤ T3 then 1 else 0, by have := qr.2.isLt; have := (dR2 i).isLt; split_ifs <;> omega⟩) p.1 p.2 +
            wordTag (qr.1 + dQ3 i + ⟨c3 + 1, by have := qr.2.isLt; have := (dR3 i).isLt; omega⟩) p.1 p.2))
        (fun yi => by
          rcases hdecomp_u yi with ⟨hq1, hr1, hq2, hr2, hq3, hr3⟩
          have hadd : ∀ (a : Fin 16384) (n m : ℕ) (hn : n < 16384) (hm : m < 16384) (hnm : n + m < 16384),
              a + ⟨n, hn⟩ + ⟨m, hm⟩ = a + ⟨n + m, hnm⟩ := fun a n m hn hm hnm => by
            apply Fin.ext; simp only [Fin.val_add]; omega
          have hadd1 : ∀ (a : Fin 16384) (n : ℕ) (hn : n < 16384) (h1 : n + 1 < 16384),
              a + ⟨n, hn⟩ + 1 = a + ⟨n + 1, h1⟩ := fun a n hn h1 => by
            rw [show (1 : Fin 16384) = ⟨1, by decide⟩ from rfl]; exact hadd a n 1 hn (by decide) h1
          have hadd_ite : ∀ (P : Prop) [Decidable P] (a : Fin 16384) (n : ℕ) (hn : n < 16384)
              (h2 : n + (if P then 1 else 0) < 16384),
              a + ⟨n, hn⟩ + (if P then 1 else 0) = a + ⟨n + (if P then 1 else 0), h2⟩ := by
            intro P _ a n hn h2; split_ifs with hP
            · exact hadd1 a n hn (by simpa only [hP, ↓reduceIte] using h2)
            · simp only [add_zero]
          have h1eq : (1 : Fin 16384) = ⟨1, by decide⟩ := rfl
          have hite_fin : ∀ (P : Prop) [Decidable P] (hP : (if P then 1 else 0) < 16384),
              (if P then (1 : Fin 16384) else 0) = ⟨if P then 1 else 0, hP⟩ := by
            intro P _ hP; split_ifs <;> rfl
          dsimp only
          rw [hq1, hr1, hq2, hr2, hq3, hr3, hadd_ite, hadd_ite, hadd1, hadd_ite, hadd_ite, hadd1, hite_fin, hite_fin, h1eq])
      rw [heqv, ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
      have hinner : ∀ r : Fin 262144,
          let c2 := (r.val + (dR2 i).val) / 262144
          let r2 := (r.val + (dR2 i).val) % 262144
          let c3 := (r.val + (dR3 i).val) / 262144
          let r3 := (r.val + (dR3 i).val) % 262144
          let T1 := 262144 - r.val
          let T2 := 262144 - r2
          let T3 := 262144 - r3
          (𝔼 q : Fin 16384,
            (chi ξ (fun p => wordTag q p.1 p.2 +
                            wordTag (q + dQ2 i + ⟨c2, by have := r.isLt; have := (dR2 i).isLt; omega⟩) p.1 p.2 +
                            wordTag (q + dQ3 i + ⟨c3, by have := r.isLt; have := (dR3 i).isLt; omega⟩) p.1 p.2) +
            flag (T1 < 22272) * chi ξ (fun p =>
              wordTag (q + ⟨1, by decide⟩) p.1 p.2 +
              wordTag (q + dQ2 i + ⟨c2 + if T2 ≤ T1 then 1 else 0, by have := r.isLt; have := (dR2 i).isLt; split_ifs <;> omega⟩) p.1 p.2 +
              wordTag (q + dQ3 i + ⟨c3 + if T3 ≤ T1 then 1 else 0, by have := r.isLt; have := (dR3 i).isLt; split_ifs <;> omega⟩) p.1 p.2) +
            flag (T2 < 22272) * chi ξ (fun p =>
              wordTag (q + ⟨if T1 ≤ T2 then 1 else 0, by split_ifs <;> decide⟩) p.1 p.2 +
              wordTag (q + dQ2 i + ⟨c2 + 1, by have := r.isLt; have := (dR2 i).isLt; omega⟩) p.1 p.2 +
              wordTag (q + dQ3 i + ⟨c3 + if T3 ≤ T2 then 1 else 0, by have := r.isLt; have := (dR3 i).isLt; split_ifs <;> omega⟩) p.1 p.2) +
            flag (T3 < 22272) * chi ξ (fun p =>
              wordTag (q + ⟨if T1 ≤ T3 then 1 else 0, by split_ifs <;> decide⟩) p.1 p.2 +
              wordTag (q + dQ2 i + ⟨c2 + if T2 ≤ T3 then 1 else 0, by have := r.isLt; have := (dR2 i).isLt; split_ifs <;> omega⟩) p.1 p.2 +
              wordTag (q + dQ3 i + ⟨c3 + 1, by have := r.isLt; have := (dR3 i).isLt; omega⟩) p.1 p.2))) =
          ∑ α : Fin 4 × Fin 4,
            (flag (idxOf 0 0 0 c2 c3 = α) +
             flag (T1 < 22272 ∧ idxOf 1 (if T2 ≤ T1 then 1 else 0) (if T3 ≤ T1 then 1 else 0) c2 c3 = α) +
             flag (T2 < 22272 ∧ idxOf (if T1 ≤ T2 then 1 else 0) 1 (if T3 ≤ T2 then 1 else 0) c2 c3 = α) +
             flag (T3 < 22272 ∧ idxOf (if T1 ≤ T3 then 1 else 0) (if T2 ≤ T3 then 1 else 0) 1 c2 c3 = α)) *
            wordMr3Vec 7 (q2Of i α).val (q3Of i α).val (fun r' => pack2 (fun b => ξ (r', b))) 0 := by
        intro r
        simp only [Finset.expect_add_distrib, ← Finset.mul_expect]
        have hr := r.isLt; have hr2 := (dR2 i).isLt; have hr3 := (dR3 i).isLt
        have hs0 := hshift_eq 0 0 0 ((r.val + (dR2 i).val) / 262144) ((r.val + (dR3 i).val) / 262144)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        simp only [show (⟨0, by omega⟩ : Fin 16384) = 0 from rfl, add_zero] at hs0
        rw [hs0,
            hshift_eq 1 _ _ _ _ (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega) (by omega),
            hshift_eq _ 1 _ _ _ (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega) (by omega) (by omega),
            hshift_eq _ _ 1 _ _ (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega) (by omega) (by omega)]
        have hpick : ∀ (P : Prop) (a0 : Fin 4 × Fin 4) (F : Fin 4 × Fin 4 → ℝ),
            flag P * F a0 = ∑ α : Fin 4 × Fin 4, flag (P ∧ a0 = α) * F α := fun P a0 F => by
          rw [Finset.sum_eq_single a0]
          · by_cases hP : P <;> simp [flag, hP]
          · intro α _ hα; rw [flag_false (fun h => hα h.2.symm), zero_mul]
          · intro h; exact absurd (Finset.mem_univ a0) h
        have hpickt : ∀ (a0 : Fin 4 × Fin 4) (F : Fin 4 × Fin 4 → ℝ),
            F a0 = ∑ α : Fin 4 × Fin 4, flag (a0 = α) * F α := fun a0 F => by
          rw [Finset.sum_eq_single a0]
          · rw [flag_true rfl, one_mul]
          · intro α _ hα; rw [flag_false (fun h => hα h.symm), zero_mul]
          · intro h; exact absurd (Finset.mem_univ a0) h
        let G : Fin 4 × Fin 4 → ℝ := fun α => wordMr3Vec 7 (q2Of i α).val (q3Of i α).val (fun r' => pack2 (fun b => ξ (r', b))) 0
        have hG0 := hpickt (idxOf 0 0 0 ((r.val + (dR2 i).val) / 262144) ((r.val + (dR3 i).val) / 262144)) G
        have hG1 := hpick (262144 - r.val < 22272)
          (idxOf 1 (if 262144 - (r.val + (dR2 i).val) % 262144 ≤ 262144 - r.val then 1 else 0)
                   (if 262144 - (r.val + (dR3 i).val) % 262144 ≤ 262144 - r.val then 1 else 0)
                   ((r.val + (dR2 i).val) / 262144) ((r.val + (dR3 i).val) / 262144)) G
        have hG2 := hpick (262144 - (r.val + (dR2 i).val) % 262144 < 22272)
          (idxOf (if 262144 - r.val ≤ 262144 - (r.val + (dR2 i).val) % 262144 then 1 else 0) 1
                 (if 262144 - (r.val + (dR3 i).val) % 262144 ≤ 262144 - (r.val + (dR2 i).val) % 262144 then 1 else 0)
                 ((r.val + (dR2 i).val) / 262144) ((r.val + (dR3 i).val) / 262144)) G
        have hG3 := hpick (262144 - (r.val + (dR3 i).val) % 262144 < 22272)
          (idxOf (if 262144 - r.val ≤ 262144 - (r.val + (dR3 i).val) % 262144 then 1 else 0)
                 (if 262144 - (r.val + (dR2 i).val) % 262144 ≤ 262144 - (r.val + (dR3 i).val) % 262144 then 1 else 0) 1
                 ((r.val + (dR2 i).val) / 262144) ((r.val + (dR3 i).val) / 262144)) G
        dsimp only [G] at hG0 hG1 hG2 hG3
        rw [hG0, hG1, hG2, hG3]
        simp only [← Finset.sum_add_distrib, ← add_mul]
      simp_rw [hinner]
      rw [Finset.expect_sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_eq_single 0]
      · rw [← Finset.expect_mul]; simp [wtOf]
      · intro s0 _ hs0; simp [wtOf, hs0]
      · intro h; exact absurd (Finset.mem_univ 0) h
    let M0 (i : Suffix) (α : Fin 4 × Fin 4) (x : blk2221Type 0 → ZMod 2) : Fin 4 → Fin 4 → ℝ :=
      Mr3Step2 ((q2Of i α).val % 4) (((q2Of i α).val / 4) % 4) ((q3Of i α).val % 4) (((q3Of i α).val / 4) % 4) x
    let M1 (i : Suffix) (α : Fin 4 × Fin 4) (x : blk2221Type 1 → ZMod 2) : Fin 4 → Fin 4 → ℝ :=
      Mr3Step2 (((q2Of i α).val / 16) % 4) (((q2Of i α).val / 64) % 4) (((q3Of i α).val / 16) % 4) (((q3Of i α).val / 64) % 4) x
    let M2 (i : Suffix) (α : Fin 4 × Fin 4) (x : blk2221Type 2 → ZMod 2) : Fin 4 → Fin 4 → ℝ :=
      Mr3Step2 (((q2Of i α).val / 256) % 4) (((q2Of i α).val / 1024) % 4) (((q3Of i α).val / 256) % 4) (((q3Of i α).val / 1024) % 4) x
    let M3 (i : Suffix) (α : Fin 4 × Fin 4) (x : blk2221Type 3 → ZMod 2) : Fin 4 → ℝ :=
      Mr3End1 (((q2Of i α).val / 4096) % 4) (((q3Of i α).val / 4096) % 4) x
    have htri : ∀ i (ξ : Suffix → (Fin 7 × Bool → ZMod 2)),
        |∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi (ξ i) z0| ≤
        ∑ α : Fin 4 × Fin 4, ∑ s0 : Fin 4, wtOf i α s0 *
          ∑ s1 : Fin 4, |M0 i α (split2221Equiv ξ (i, 0)) s0 s1| *
            ∑ s2 : Fin 4, |M1 i α (split2221Equiv ξ (i, 1)) s1 s2| *
              ∑ s3 : Fin 4, |M2 i α (split2221Equiv ξ (i, 2)) s2 s3| * |M3 i α (split2221Equiv ξ (i, 3)) s3| := by
      intro i ξ
      rw [hwalsh i (ξ i)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s0 _ => ?_)
      rw [abs_mul, abs_of_nonneg (hwt_nn i α s0)]
      refine mul_le_mul_of_nonneg_left ?_ (hwt_nn i α s0)
      rw [wordMr3Vec_factor]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s1 _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s2 _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s3 _ => ?_)
      rw [abs_mul]; rfl
    have hstep1 :
        (1 / (2 ^ Module.finrank (ZMod 2) W : ℝ)) *
          ∑ ξ ∈ subFinset W, ∏ i : Suffix, |∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi (ξ i) z0| ≤
        (1 / (2 ^ Module.finrank (ZMod 2) W : ℝ)) *
          ∑ ξ ∈ subFinset W, ∏ i : Suffix,
            (∑ α : Fin 4 × Fin 4, ∑ s0 : Fin 4, wtOf i α s0 *
              ∑ s1 : Fin 4, |M0 i α (split2221Equiv ξ (i, 0)) s0 s1| *
                ∑ s2 : Fin 4, |M1 i α (split2221Equiv ξ (i, 1)) s1 s2| *
                  ∑ s3 : Fin 4, |M2 i α (split2221Equiv ξ (i, 2)) s2 s3| * |M3 i α (split2221Equiv ξ (i, 3)) s3|) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun ξ _ => Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => htri i ξ)
        (by positivity)
    refine hstep1.trans ?_
    let W' := W.map split2221Equiv.toLinearMap
    have hdimW' : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) W' :=
      (split2221Equiv.submoduleMap W).finrank_eq
    have himg : subFinset W' = (subFinset W).image split2221Equiv := by
      ext η
      simp only [W', mem_subFinset, Finset.mem_image, Submodule.mem_map, LinearEquiv.coe_coe]
    have hsumW' :
        (∑ ξ ∈ subFinset W, ∏ i : Suffix,
          (∑ α : Fin 4 × Fin 4, ∑ s0 : Fin 4, wtOf i α s0 *
            ∑ s1 : Fin 4, |M0 i α (split2221Equiv ξ (i, 0)) s0 s1| *
              ∑ s2 : Fin 4, |M1 i α (split2221Equiv ξ (i, 1)) s1 s2| *
                ∑ s3 : Fin 4, |M2 i α (split2221Equiv ξ (i, 2)) s2 s3| * |M3 i α (split2221Equiv ξ (i, 3)) s3|)) =
        ∑ η ∈ subFinset W', ∏ i : Suffix,
          (∑ α : Fin 4 × Fin 4, ∑ s0 : Fin 4, wtOf i α s0 *
            ∑ s1 : Fin 4, |M0 i α (η (i, 0)) s0 s1| *
              ∑ s2 : Fin 4, |M1 i α (η (i, 1)) s1 s2| *
                ∑ s3 : Fin 4, |M2 i α (η (i, 2)) s2 s3| * |M3 i α (η (i, 3)) s3|) := by
      rw [himg, Finset.sum_image (fun _ _ _ _ h => split2221Equiv.injective h)]
    rw [hdimW', hsumW']
    have hcb := chain2221_subspace_lf_bound W' wtOf hwt_nn M0 M1 M2 M3
      (B := 4 / 5) (Cstep := 135 / 100) (Cend := 1) (mass := 1285 / 1024)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hwt_mass
      (fun i α s =>
        (lfFactor_congr_equiv (Equiv.cast (rfl : (Fin 2 × Bool) = blk2221Type 0)) (4 / 5)
          (fun x => ∑ s', |M0 i α x s s'|) (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans_le
          (lfFactor_Mr3Step2_le
            ⟨(q2Of i α).val % 4, Nat.mod_lt _ (by decide)⟩ ⟨((q2Of i α).val / 4) % 4, Nat.mod_lt _ (by decide)⟩
            ⟨(q3Of i α).val % 4, Nat.mod_lt _ (by decide)⟩ ⟨((q3Of i α).val / 4) % 4, Nat.mod_lt _ (by decide)⟩ s))
      (fun i α s =>
        (lfFactor_congr_equiv (Equiv.cast (rfl : (Fin 2 × Bool) = blk2221Type 1)) (4 / 5)
          (fun x => ∑ s', |M1 i α x s s'|) (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans_le
          (lfFactor_Mr3Step2_le
            ⟨((q2Of i α).val / 16) % 4, Nat.mod_lt _ (by decide)⟩ ⟨((q2Of i α).val / 64) % 4, Nat.mod_lt _ (by decide)⟩
            ⟨((q3Of i α).val / 16) % 4, Nat.mod_lt _ (by decide)⟩ ⟨((q3Of i α).val / 64) % 4, Nat.mod_lt _ (by decide)⟩ s))
      (fun i α s =>
        (lfFactor_congr_equiv (Equiv.cast (rfl : (Fin 2 × Bool) = blk2221Type 2)) (4 / 5)
          (fun x => ∑ s', |M2 i α x s s'|) (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans_le
          (lfFactor_Mr3Step2_le
            ⟨((q2Of i α).val / 256) % 4, Nat.mod_lt _ (by decide)⟩ ⟨((q2Of i α).val / 1024) % 4, Nat.mod_lt _ (by decide)⟩
            ⟨((q3Of i α).val / 256) % 4, Nat.mod_lt _ (by decide)⟩ ⟨((q3Of i α).val / 1024) % 4, Nat.mod_lt _ (by decide)⟩ s))
      (fun i α s =>
        (lfFactor_congr_equiv (Equiv.cast (rfl : (Fin 1 × Bool) = blk2221Type 3)) (4 / 5)
          (fun x => |M3 i α x s|) (fun _ => abs_nonneg _)).trans_le
          (lfFactor_Mr3End1_le
            ⟨((q2Of i α).val / 4096) % 4, Nat.mod_lt _ (by decide)⟩
            ⟨((q3Of i α).val / 4096) % 4, Nat.mod_lt _ (by decide)⟩ s))
    refine hcb.trans ?_
    have hpow : (4 / 5 : ℝ) ^ Module.finrank (ZMod 2) W' ≤ (4 / 5 : ℝ) ^ (5516 - w.card) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hdimW' ▸ hdimW)
    simpa only [mul_one] using mul_le_mul_of_nonneg_right hpow (by positivity)

/-! ## Section 3: Case 4 (`r = 2`, no loop) via seamless `L^4` `Sym^4` + `blur_cs_double` -/

/-- Elementary 4th-power convexity: `((1 - t) * x + t * y)^4 ≤ (1 - t) * x^4 + t * y^4` for `t ∈ [0, 1]`. -/
private theorem pow_four_convex {x y t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * x + t * y) ^ 4 ≤ (1 - t) * x ^ 4 + t * y ^ 4 := by
  have hsq : ∀ a b : ℝ, ((1 - t) * a + t * b) ^ 2 ≤ (1 - t) * a ^ 2 + t * b ^ 2 := fun a b => by
    have : (1 - t) * a ^ 2 + t * b ^ 2 - ((1 - t) * a + t * b) ^ 2 = t * (1 - t) * (a - b) ^ 2 := by ring
    nlinarith [sq_nonneg (a - b), mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  calc ((1 - t) * x + t * y) ^ 4
      = (((1 - t) * x + t * y) ^ 2) ^ 2 := by ring
    _ ≤ ((1 - t) * x ^ 2 + t * y ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) (hsq x y) 2
    _ ≤ (1 - t) * (x ^ 2) ^ 2 + t * (y ^ 2) ^ 2 := hsq (x ^ 2) (y ^ 2)
    _ = (1 - t) * x ^ 4 + t * y ^ 4 := by ring

/-- Exact `Sym^4` real value at `(q, p)` with linear `a`-widening weights `a0 = 1 - p + w, a1 = p + w`. -/
private def sym4Val (q : ℕ) (p : ℝ) : ℝ :=
  let w : ℝ := 87 / 1024
  let a0 := 1 - p + w
  let a1 := p + w
  (a0 ^ 4 * ((s4VecOf q).1 : ℝ) +
   6 * a0 ^ 2 * a1 ^ 2 * ((s4VecOf q).2.1 : ℝ) +
   a1 ^ 4 * ((s4VecOf q).2.2 : ℝ)) / (64 : ℝ) ^ 7

/-- Convexity of `p ↦ sym4Val q p`: maximized at interval endpoints `[pLo, pHi]`. -/
private theorem sym4Val_le_endpoints (q : ℕ) {pLo pHi p : ℝ} (h1 : pLo ≤ p) (h2 : p ≤ pHi) :
    sym4Val q p ≤ max (sym4Val q pLo) (sym4Val q pHi) := by
  have hsym : ∀ r : ℝ, sym4Val q r =
      ∑ ξ : Fin 7 → Fin 4, ((1 - r + 87 / 1024) * (wordT2Vec 7 q ξ).1 + (r + 87 / 1024) * (wordT2Vec 7 q ξ).2) ^ 4 :=
    fun r => (sym4_word_eq q (1 - r + 87 / 1024) (r + 87 / 1024)).symm
  by_cases heq : pLo = pHi
  · have : p = pLo := le_antisymm (heq ▸ h2) h1
    rw [this]; exact le_max_left _ _
  have hpos : 0 < pHi - pLo := sub_pos.mpr (lt_of_le_of_ne (h1.trans h2) heq)
  set t : ℝ := (p - pLo) / (pHi - pLo)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
  have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hp : p = (1 - t) * pLo + t * pHi := by
    unfold t; field_simp; ring
  rw [hsym p, hsym pLo, hsym pHi]
  have hcomb : ∑ ξ : Fin 7 → Fin 4,
      ((1 - p + 87 / 1024) * (wordT2Vec 7 q ξ).1 + (p + 87 / 1024) * (wordT2Vec 7 q ξ).2) ^ 4 ≤
      (1 - t) * (∑ ξ : Fin 7 → Fin 4,
        ((1 - pLo + 87 / 1024) * (wordT2Vec 7 q ξ).1 + (pLo + 87 / 1024) * (wordT2Vec 7 q ξ).2) ^ 4) +
      t * (∑ ξ : Fin 7 → Fin 4,
        ((1 - pHi + 87 / 1024) * (wordT2Vec 7 q ξ).1 + (pHi + 87 / 1024) * (wordT2Vec 7 q ξ).2) ^ 4) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ξ _ => ?_
    have hlin : (1 - p + 87 / 1024) * (wordT2Vec 7 q ξ).1 + (p + 87 / 1024) * (wordT2Vec 7 q ξ).2 =
        (1 - t) * ((1 - pLo + 87 / 1024) * (wordT2Vec 7 q ξ).1 + (pLo + 87 / 1024) * (wordT2Vec 7 q ξ).2) +
        t * ((1 - pHi + 87 / 1024) * (wordT2Vec 7 q ξ).1 + (pHi + 87 / 1024) * (wordT2Vec 7 q ξ).2) := by
      rw [hp]; ring
    rw [hlin]; exact pow_four_convex ht0 ht1
  refine hcomb.trans ?_
  set M := max (∑ ξ : Fin 7 → Fin 4, ((1 - pLo + 87 / 1024) * (wordT2Vec 7 q ξ).1 + (pLo + 87 / 1024) * (wordT2Vec 7 q ξ).2) ^ 4)
               (∑ ξ : Fin 7 → Fin 4, ((1 - pHi + 87 / 1024) * (wordT2Vec 7 q ξ).1 + (pHi + 87 / 1024) * (wordT2Vec 7 q ξ).2) ^ 4)
  calc (1 - t) * _ + t * _ ≤ (1 - t) * M + t * M :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht1))
                   (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
    _ = M := by ring

/-- Exact identity connecting `sym4Val q (pNum / 1024)` with `dot3 (uVec pNum) (s4VecOf q) / 2^82`. -/
private theorem sym4Val_at_grid (q pNum : ℕ) (hp : pNum ≤ 1024) :
    sym4Val q ((pNum : ℝ) / 1024) = (dot3 (uVec pNum) (s4VecOf q) : ℝ) / ((2 : ℝ) ^ 82) := by
  unfold sym4Val dot3 uVec
  dsimp only
  have h1 : (1 : ℝ) - (pNum : ℝ) / 1024 + 87 / 1024 = ((1111 - pNum : ℕ) : ℝ) / 1024 := by
    rw [Nat.cast_sub (by omega : pNum ≤ 1111)]; push_cast; ring
  have h2 : (pNum : ℝ) / 1024 + 87 / 1024 = ((pNum + 87 : ℕ) : ℝ) / 1024 := by
    push_cast; ring
  rw [h1, h2]
  push_cast
  ring

/-- `qrt (sym4Val q p) ≤ (ceilRoot4 ((max (dot3 uLo v) (dot3 uHi v) + shift58 - 1) / shift58) : ℝ) / 64`. -/
private theorem qrt_sym4Val_le_ceilRoot4 (q pLo pHi : ℕ) (hLo : pLo ≤ 1024) (hHi : pHi ≤ 1024)
    {p : ℝ} (hp1 : (pLo : ℝ) / 1024 ≤ p) (hp2 : p ≤ (pHi : ℝ) / 1024)
    {X : ℕ} (hX : max (dot3 (uVec pLo) (s4VecOf q)) (dot3 (uVec pHi) (s4VecOf q)) ≤ X) :
    qrt (sym4Val q p) ≤ (ceilRoot4 ((X + shift58 - 1) / shift58) : ℝ) / 64 := by
  have h1 := sym4Val_le_endpoints q hp1 hp2
  rw [sym4Val_at_grid q pLo hLo, sym4Val_at_grid q pHi hHi] at h1
  have h2 : max ((dot3 (uVec pLo) (s4VecOf q) : ℝ) / (2 : ℝ) ^ 82)
                ((dot3 (uVec pHi) (s4VecOf q) : ℝ) / (2 : ℝ) ^ 82) ≤ (X : ℝ) / (2 : ℝ) ^ 82 := by
    refine max_le (div_le_div_of_nonneg_right ?_ (by positivity)) (div_le_div_of_nonneg_right ?_ (by positivity))
    · exact_mod_cast le_trans (le_max_left _ _) hX
    · exact_mod_cast le_trans (le_max_right _ _) hX
  have hceil : (X : ℕ) ≤ ceilRoot4 ((X + shift58 - 1) / shift58) ^ 4 * shift58 := by
    have hdiv : X ≤ ((X + shift58 - 1) / shift58) * shift58 := by
      have hs : 0 < shift58 := by decide
      have hdm := Nat.div_add_mod (X + shift58 - 1) shift58
      rw [mul_comm] at hdm
      have hlt := Nat.mod_lt (X + shift58 - 1) hs
      omega
    exact hdiv.trans (Nat.mul_le_mul_right shift58 (ceilRoot4_spec _))
  have hpow : (X : ℝ) / (2 : ℝ) ^ 82 ≤ ((ceilRoot4 ((X + shift58 - 1) / shift58) : ℝ) / 64) ^ 4 := by
    have hcast : (X : ℝ) ≤ (ceilRoot4 ((X + shift58 - 1) / shift58) : ℝ) ^ 4 * (shift58 : ℝ) := by
      exact_mod_cast hceil
    have hs58 : (shift58 : ℝ) = (2 : ℝ) ^ 58 := by unfold shift58; norm_num
    rw [hs58] at hcast
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (X : ℝ) * 64 ^ 4
        ≤ (ceilRoot4 ((X + shift58 - 1) / shift58) : ℝ) ^ 4 * (2 : ℝ) ^ 58 * 64 ^ 4 :=
          mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = (ceilRoot4 ((X + shift58 - 1) / shift58) : ℝ) ^ 4 * (2 : ℝ) ^ 82 := by ring
  exact qrt_le_of_le_pow_four (by positivity) ((h1.trans h2).trans hpow)

/-- Score of one bin `b ∈ Fin 4` at `(vPrev, v)`. -/
private def binScoreVec (vPrev v : ℕ × ℕ × ℕ) (b : Fin 4) : ℕ :=
  if b = 0 then
    let x0 := max (max (dot3 u0sLo v) (dot3 u0sHi v)) (max (dot3 u0pLo vPrev) (dot3 u0pHi vPrev))
    ceilRoot4 ((x0 + shift58 - 1) / shift58)
  else if b = 1 then evalBin u1Lo u1Hi v
  else if b = 2 then evalBin u2Lo u2Hi v
  else evalBin u3Lo u3Hi v

private def binScore (q : Fin 16384) (b : Fin 4) : ℕ :=
  binScoreVec (s4VecOf ((q.val + 16383) % 16384)) (s4VecOf q.val) b

private theorem sum_binScoreVec (vPrev v : ℕ × ℕ × ℕ) :
    (∑ b : Fin 4, binScoreVec vPrev v b) = leafScore vPrev v := by
  rw [Fin.sum_univ_four]
  unfold binScoreVec leafScore
  simp only [show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte]

private theorem sum_binScore (q : Fin 16384) :
    (∑ b : Fin 4, binScore q b) = leafScore (s4VecOf ((q.val + 16383) % 16384)) (s4VecOf q.val) :=
  sum_binScoreVec _ _

private theorem binScore_0 (q : Fin 16384) :
    binScore q 0 = ceilRoot4 ((max (max (dot3 (uVec 0) (s4VecOf q.val)) (dot3 (uVec 256) (s4VecOf q.val)))
      (max (dot3 (uVec 937) (s4VecOf ((q.val + 16383) % 16384))) (dot3 (uVec 1024) (s4VecOf ((q.val + 16383) % 16384)))) +
      shift58 - 1) / shift58) := by
  unfold binScore binScoreVec u0sLo u0sHi u0pLo u0pHi; simp only [↓reduceIte]

private theorem binScore_1 (q : Fin 16384) :
    binScore q 1 = ceilRoot4 ((max (dot3 (uVec 169) (s4VecOf q.val)) (dot3 (uVec 512) (s4VecOf q.val)) +
      shift58 - 1) / shift58) := by
  unfold binScore binScoreVec evalBin u1Lo u1Hi; simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]

private theorem binScore_2 (q : Fin 16384) :
    binScore q 2 = ceilRoot4 ((max (dot3 (uVec 425) (s4VecOf q.val)) (dot3 (uVec 768) (s4VecOf q.val)) +
      shift58 - 1) / shift58) := by
  unfold binScore binScoreVec evalBin u2Lo u2Hi
  simp only [show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte]

private theorem binScore_3 (q : Fin 16384) :
    binScore q 3 = ceilRoot4 ((max (dot3 (uVec 681) (s4VecOf q.val)) (dot3 (uVec 1024) (s4VecOf q.val)) +
      shift58 - 1) / shift58) := by
  unfold binScore binScoreVec evalBin u3Lo u3Hi
  simp only [show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte]

/-- Case 4 (`r = 2`, no loop): `s = {(a, b), (a, c)}` with `c < b < a`. -/
theorem branch_case4 {ρ : Type} [Fintype ρ] [Nonempty ρ]
    (v : Exposure.Trace ρ) (a b c : ℕ) (w : Finset Op) (hba : b < a) (hcb : c < b)
    (hw : orderedEdges w) (he : ∀ p ∈ w, p.1 < a) (ha : Seam.ready v a) (hb : Seam.ready v b) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧
      edgesum {(a, b), (a, c)} (v.get R z) ∈ Grouped.targets w (v.get R z))) ≤
      2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - w.card) * (235 / 100 : ℝ) ^ 394) := by
  have hbc_ne : (a, b) ≠ (a, c) := fun h => (Nat.ne_of_gt hcb) (congrArg Prod.snd h)
  let P : RingTape → ρ → Space → Prop :=
    fun R z x => label x (v.get R z b) + label x (v.get R z c) ∈ Grouped.targets w (v.get R z)
  let qDiff (Δ : Word) : Fin 16384 := ⟨Δ.val / 262144, by have := Δ.isLt; omega⟩
  let rDiff (Δ : Word) : Fin 262144 := ⟨Δ.val % 262144, Nat.mod_lt _ (by decide)⟩
  let cov (bv cv : Space) (i : Suffix) (yi : Word) (z0 : Fin 7 × Bool → ZMod 2) : Prop :=
    let u := qWord (-(yi.val : ℤ) - ((bv i).val : ℤ))
    let r := (rWord (-(yi.val : ℤ) - ((bv i).val : ℤ))).val
    let qD := qDiff (bv i - cv i)
    let rD := (rDiff (bv i - cv i)).val
    (r + rD < 262144 ∧ z0 = fun p => wordTag u p.1 p.2 + wordTag (u + qD) p.1 p.2) ∨
    (262144 ≤ r + rD ∧ z0 = fun p => wordTag u p.1 p.2 + wordTag (u + qD + 1) p.1 p.2) ∨
    (262144 - 22272 ≤ r ∧ z0 = fun p => wordTag (u + 1) p.1 p.2 + wordTag (u + 1 + qD) p.1 p.2) ∨
    (262144 - 22272 ≤ (r + rD) % 262144 ∧
      let sft : Fin 16384 := if r + rD < 262144 then 0 else 1
      z0 = fun p => wordTag (u + sft) p.1 p.2 + wordTag (u + sft + qD + 1) p.1 p.2)
  let Q : RingTape → ρ → Space → Prop :=
    fun R z y => ∃ m ∈ Grouped.targets w (v.get R z),
      ∀ i : Suffix, cov (v.get R z b) (v.get R z c) i (y i) (flatMarks m i)
  let Ψ (Δ : Space) : ℝ := ∏ i : Suffix, qrt (sym4Val (qDiff (Δ i)).val ((rDiff (Δ i)).val / 262144 : ℝ))
  let Ψwid (Δ : Space) : ℝ :=
    ∏ i : Suffix, (binScore (qDiff (Δ i)) ⟨(rDiff (Δ i)).val / 65536, by have := (rDiff (Δ i)).isLt; omega⟩ : ℝ) / 64
  have hrew : ∀ R z, flag (v.ok R z a ∧ edgesum {(a, b), (a, c)} (v.get R z) ∈ Grouped.targets w (v.get R z)) =
      flag (v.ok R z a ∧ P R z (v.get R z a)) := fun R z => by
    simp only [P, edgesum, Finset.sum_pair hbc_ne]
  simp_rw [hrew]
  refine blur_cs_double v a b c hba hcb ha hb P Q ?_ ?_ Ψ Ψwid
    (fun _ => Finset.prod_nonneg fun _ _ => qrt_nonneg _)
    (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
    ?_ (C := (qrt (1 / 2)) ^ (5516 - w.card)) (EΨ := (235 / 100 : ℝ) ^ 394)
    (pow_nonneg (qrt_nonneg _) _) (by positivity) ?_ ?_
  · intro R z z' x hlt hp
    unfold P at hp ⊢
    rw [← hlt b hba, ← hlt c (hcb.trans hba), ← Grouped.same w a hw he _ _ hlt]
    exact hp
  · intro R z x hp d
    refine ⟨label x (v.get R z b) + label x (v.get R z c), hp, fun i => ?_⟩
    set y := x + widen d
    set ub := -((y i).val : ℤ) - ((v.get R z b i).val : ℤ)
    set uc := -((y i).val : ℤ) - ((v.get R z c i).val : ℤ)
    have hdi : (d i).val < 22272 := (d i).isLt
    have htag : flatMarks (label x (v.get R z b) + label x (v.get R z c)) i =
        fun p => wordTag (qWord (ub + (d i).val)) p.1 p.2 + wordTag (qWord (uc + (d i).val)) p.1 p.2 := by
      funext p
      have h1 := pair_sub_widen x (v.get R z b) d i
      have h2 := pair_sub_widen x (v.get R z c) d i
      change Rectangle.tag (Rectangle.pair x (v.get R z b) i) p.1 p.2 +
             Rectangle.tag (Rectangle.pair x (v.get R z c) i) p.1 p.2 = _
      rw [tag_congr h1, tag_congr h2, tag_eq_wordTag, tag_eq_wordTag]
      dsimp only [Rectangle.pair, ub, uc, y]
    dsimp only [cov]
    rw [htag, qWord_add_small_eq ub (by omega), qWord_add_small_eq uc (by omega)]
    -- Express `qWord uc` and `rWord uc` in terms of `u = qWord ub, r = rWord ub, qD, rD`
    set u := qWord ub
    set r := (rWord ub).val
    set qD := qDiff (v.get R z b i - v.get R z c i)
    set rD := (rDiff (v.get R z b i - v.get R z c i)).val
    have hdiff_mod : ((v.get R z b i).val : ℤ) - ((v.get R z c i).val : ℤ) ≡
        262144 * (qD.val : ℤ) + (rD : ℤ) [ZMOD 2 ^ 32] :=
      word_sub_mod_qr (v.get R z b i) (v.get R z c i)
    have huc : qWord uc = u + qD + (if r + rD < 262144 then 0 else 1) ∧
               (rWord uc).val = (r + rD) % 262144 := by
      have hdb := word_decomp ub
      have hsum : (uc + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
          (262144 * ((u.val : ℤ) + (qD.val : ℤ)) + ((r : ℤ) + (rD : ℤ))) % (2 ^ 32 : ℤ) := by
        have h1 : uc + 262144 * 10922 + 131072 =
            (ub + 262144 * 10922 + 131072) + (((v.get R z b i).val : ℤ) - ((v.get R z c i).val : ℤ)) := by
          unfold ub uc; ring
        unfold Int.ModEq at hdiff_mod
        rw [h1, Int.add_emod, hdb, hdiff_mod, Int.add_emod_emod]
        congr 1; ring
      have hr := (rWord ub).isLt; have hr' := (rDiff (v.get R z b i - v.get R z c i)).isLt
      have hqr := qr_of_linear (Q := u.val + qD.val) (R := r + rD) (by simpa only [Nat.cast_add] using hsum)
      refine ⟨Fin.ext ?_, hqr.2⟩
      rw [hqr.1]
      by_cases hlt : r + rD < 262144
      · simp only [hlt, ↓reduceIte, add_zero, Fin.val_add, show (r + rD) / 262144 = 0 by omega]
      · simp only [hlt, ↓reduceIte, Fin.val_add, Fin.val_one, Nat.mod_add_mod,
          show (r + rD) / 262144 = 1 by omega]
    rw [huc.1, huc.2]
    have hr : r < 262144 := (rWord ub).isLt
    have hr' : rD < 262144 := (rDiff (v.get R z b i - v.get R z c i)).isLt
    by_cases hjb : 262144 - r ≤ (d i).val
    · by_cases hjc : 262144 - (r + rD) % 262144 ≤ (d i).val
      · by_cases hc0 : r + rD < 262144
        · right; right; left
          refine ⟨by omega, ?_⟩
          simp only [hjb, hjc, hc0, ↓reduceIte, add_zero]
          funext p; congr 2; ring
        · right; right; right
          refine ⟨by omega, ?_⟩
          simp only [hjb, hjc, hc0, ↓reduceIte]
          funext p; congr 2; ring
      · have hc0 : ¬(r + rD < 262144) := by omega
        right; right; left
        refine ⟨by omega, ?_⟩
        simp only [hjb, hjc, hc0, ↓reduceIte, add_zero]
        funext p; congr 2; ring
    · by_cases hjc : 262144 - (r + rD) % 262144 ≤ (d i).val
      · have hc0 : r + rD < 262144 := by omega
        right; right; right
        refine ⟨by omega, ?_⟩
        simp only [hjb, hjc, hc0, ↓reduceIte, add_zero]
      · by_cases hc0 : r + rD < 262144
        · left
          refine ⟨hc0, ?_⟩
          simp only [hjb, hjc, hc0, ↓reduceIte, add_zero]
        · right; left
          refine ⟨by omega, ?_⟩
          simp only [hjb, hjc, hc0, ↓reduceIte, add_zero]
  · -- `Ψ Δ ≤ Ψwid (Δ + widen d)` (4-bin `b`-widening bound!)
    intro Δ d
    refine Finset.prod_le_prod₀ (fun _ _ => qrt_nonneg _) fun i _ => ?_
    set x := Δ i
    set δ := (d i).val
    have hδ : δ < 22272 := (d i).isLt
    set y := (Δ + widen d) i
    have hy_val : y.val = (x.val + δ) % 2 ^ 32 := by
      simp only [y, widen, Pi.add_apply, Fin.val_add]; rfl
    set qx := qDiff x; set rx := (rDiff x).val
    set qy := qDiff y; set ry := (rDiff y).val
    have hrx : rx < 262144 := (rDiff x).isLt
    have hry : ry < 262144 := (rDiff y).isLt
    have hqx : qx.val < 16384 := qx.isLt
    have hqy : qy.val < 16384 := qy.isLt
    have hx_eq : x.val = 262144 * qx.val + rx := (Nat.div_add_mod x.val 262144).symm
    have hy_eq : y.val = 262144 * qy.val + ry := (Nat.div_add_mod y.val 262144).symm
    have hbin : ry / 65536 < 4 := by omega
    set bIdx : Fin 4 := ⟨ry / 65536, hbin⟩
    -- Either `rx + δ < 262144` (so `qx = qy` and `ry = rx + δ`), or `rx + δ ≥ 262144` (so `qx = (qy + 16383) % 16384` and `ry = rx + δ - 262144 < 22272`, forcing `bIdx = 0`!).
    by_cases hwrap : rx + δ < 262144
    · have hqeq : qx.val = qy.val ∧ ry = rx + δ := by
        have hxlt := x.isLt
        have hlt : x.val + δ < 2 ^ 32 := by omega
        rw [Nat.mod_eq_of_lt hlt] at hy_val
        omega
      rw [hqeq.1]
      rcases (by omega : ry < 65536 ∨ (65536 ≤ ry ∧ ry < 131072) ∨ (131072 ≤ ry ∧ ry < 196608) ∨ 196608 ≤ ry)
        with hb0 | ⟨hb1a, hb1b⟩ | ⟨hb2a, hb2b⟩ | hb3
      · have hbi : bIdx = 0 := Fin.ext (by dsimp only [bIdx]; omega)
        rw [hbi, binScore_0]
        have hrange : ((0 : ℕ) : ℝ) / 1024 ≤ (rx : ℝ) / 262144 ∧ (rx : ℝ) / 262144 ≤ ((256 : ℕ) : ℝ) / 1024 := by
          constructor
          · norm_num; positivity
          · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; exact_mod_cast (by omega : rx * 1024 ≤ 256 * 262144)
        exact qrt_sym4Val_le_ceilRoot4 qy.val 0 256 (by decide) (by decide) hrange.1 hrange.2 (le_max_left _ _)
      · have hbi : bIdx = 1 := Fin.ext (by dsimp only [bIdx]; omega)
        rw [hbi, binScore_1]
        have hrange : ((169 : ℕ) : ℝ) / 1024 ≤ (rx : ℝ) / 262144 ∧ (rx : ℝ) / 262144 ≤ ((512 : ℕ) : ℝ) / 1024 := by
          constructor
          · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; exact_mod_cast (by omega : 169 * 262144 ≤ rx * 1024)
          · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; exact_mod_cast (by omega : rx * 1024 ≤ 512 * 262144)
        exact qrt_sym4Val_le_ceilRoot4 qy.val 169 512 (by decide) (by decide) hrange.1 hrange.2 le_rfl
      · have hbi : bIdx = 2 := Fin.ext (by dsimp only [bIdx]; omega)
        rw [hbi, binScore_2]
        have hrange : ((425 : ℕ) : ℝ) / 1024 ≤ (rx : ℝ) / 262144 ∧ (rx : ℝ) / 262144 ≤ ((768 : ℕ) : ℝ) / 1024 := by
          constructor
          · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; exact_mod_cast (by omega : 425 * 262144 ≤ rx * 1024)
          · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; exact_mod_cast (by omega : rx * 1024 ≤ 768 * 262144)
        exact qrt_sym4Val_le_ceilRoot4 qy.val 425 768 (by decide) (by decide) hrange.1 hrange.2 le_rfl
      · have hbi : bIdx = 3 := Fin.ext (by dsimp only [bIdx]; omega)
        rw [hbi, binScore_3]
        have hrange : ((681 : ℕ) : ℝ) / 1024 ≤ (rx : ℝ) / 262144 ∧ (rx : ℝ) / 262144 ≤ ((1024 : ℕ) : ℝ) / 1024 := by
          constructor
          · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; exact_mod_cast (by omega : 681 * 262144 ≤ rx * 1024)
          · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; exact_mod_cast (by omega : rx * 1024 ≤ 1024 * 262144)
        exact qrt_sym4Val_le_ceilRoot4 qy.val 681 1024 (by decide) (by decide) hrange.1 hrange.2 le_rfl
    · have hqprev : qx.val = (qy.val + 16383) % 16384 ∧ ry = rx + δ - 262144 := by
        have hxlt := x.isLt
        by_cases htop : x.val + δ < 2 ^ 32
        · rw [Nat.mod_eq_of_lt htop] at hy_val; omega
        · have : (x.val + δ) % 2 ^ 32 = x.val + δ - 2 ^ 32 := by omega
          rw [this] at hy_val; omega
      have hb0 : bIdx = 0 := Fin.ext (by dsimp only [bIdx]; omega)
      rw [hb0, binScore_0, hqprev.1]
      have hrange : ((937 : ℕ) : ℝ) / 1024 ≤ (rx : ℝ) / 262144 ∧ (rx : ℝ) / 262144 ≤ ((1024 : ℕ) : ℝ) / 1024 := by
        constructor
        · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; exact_mod_cast (by omega : 937 * 262144 ≤ rx * 1024)
        · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; exact_mod_cast (by omega : rx * 1024 ≤ 1024 * 262144)
      exact qrt_sym4Val_le_ceilRoot4 ((qy.val + 16383) % 16384) 937 1024 (by decide) (by decide)
        hrange.1 hrange.2 (le_max_right _ _)
  · -- `𝔼 y, flag (Q R z y) ≤ (qrt (1/2))^(5516 - w.card) * Ψ (v.get R z b - v.get R z c)`
    intro R z
    let cnt (i : Suffix) (yi : Word) (z0 : Fin 7 × Bool → ZMod 2) : ℝ :=
      let u := qWord (-(yi.val : ℤ) - ((v.get R z b i).val : ℤ))
      let r := (rWord (-(yi.val : ℤ) - ((v.get R z b i).val : ℤ))).val
      let qD := qDiff (v.get R z b i - v.get R z c i)
      let rD := (rDiff (v.get R z b i - v.get R z c i)).val
      flag (r + rD < 262144 ∧ z0 = fun p => wordTag u p.1 p.2 + wordTag (u + qD) p.1 p.2) +
      flag (262144 ≤ r + rD ∧ z0 = fun p => wordTag u p.1 p.2 + wordTag (u + qD + 1) p.1 p.2) +
      flag (262144 - 22272 ≤ r ∧ z0 = fun p => wordTag (u + 1) p.1 p.2 + wordTag (u + 1 + qD) p.1 p.2) +
      flag (262144 - 22272 ≤ (r + rD) % 262144 ∧
        let sft : Fin 16384 := if r + rD < 262144 then 0 else 1
        z0 = fun p => wordTag (u + sft) p.1 p.2 + wordTag (u + sft + qD + 1) p.1 p.2)
    have hcov_le : ∀ i yi z0, flag (cov (v.get R z b) (v.get R z c) i yi z0) ≤ cnt i yi z0 :=
      fun i yi z0 => by
        dsimp only [cov, cnt]
        have h4 : ∀ a b c d : ℝ, a + b + c + d = a + (b + (c + d)) := fun _ _ _ _ => by ring
        rw [h4]
        refine (flag_union id).trans (add_le_add le_rfl ?_)
        refine (flag_union id).trans (add_le_add le_rfl (flag_union id))
    have hsc := space_cover_le_targets w (v.get R z) (cov (v.get R z b) (v.get R z c)) cnt
      (fun _ _ _ => add_nonneg (add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _)) (flag_nonneg _))
      hcov_le
    refine hsc.trans ?_
    let μ : Suffix → (Fin 7 × Bool → ZMod 2) → ℝ := fun i z0 => 𝔼 yi : Word, cnt i yi z0
    have htl := targets_lf_bound w (v.get R z) μ
      (fun i z0 => Finset.expect_nonneg fun _ _ =>
        add_nonneg (add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _)) (flag_nonneg _))
      (qrt_pos (by norm_num : (0 : ℝ) < 1 / 2)) qrt_half_lt_one
    refine htl.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (qrt_nonneg _) _))
    refine Finset.prod_le_prod₀ (fun i _ => lfFactor_nonneg (qrt_pos (by norm_num)) _ (fun _ => abs_nonneg _)) fun i _ => ?_
    refine (lfFactor_le_l4 _ (fun _ => abs_nonneg _)).trans ?_
    -- Compute `∑ z0, μ i z0 * chi ξ z0 = a0 * M0 + a1 * M1`!
    set qD := qDiff (v.get R z b i - v.get R z c i)
    set rD := rDiff (v.get R z b i - v.get R z c i)
    set p : ℝ := (rD.val : ℝ) / 262144
    have hwalsh : ∀ ξ : Fin 7 × Bool → ZMod 2,
        (∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0) =
        (1 - p + 87 / 1024) * (wordT2Vec 7 qD.val (fun r => pack2 (fun b => ξ (r, b)))).1 +
        (p + 87 / 1024) * (wordT2Vec 7 qD.val (fun r => pack2 (fun b => ξ (r, b)))).2 := by
      intro ξ
      have hsw : (∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0) =
          𝔼 yi : Word, ∑ z0 : Fin 7 × Bool → ZMod 2, cnt i yi z0 * chi ξ z0 := by
        simp only [μ, Finset.expect_mul]; rw [← Finset.expect_sum_comm]
      rw [hsw]
      have hpt : ∀ yi : Word,
          (∑ z0 : Fin 7 × Bool → ZMod 2, cnt i yi z0 * chi ξ z0) =
          let u := qWord (-(yi.val : ℤ) - ((v.get R z b i).val : ℤ))
          let r := (rWord (-(yi.val : ℤ) - ((v.get R z b i).val : ℤ))).val
          flag (r + rD.val < 262144) * chi ξ (fun t => wordTag u t.1 t.2 + wordTag (u + qD) t.1 t.2) +
          flag (262144 ≤ r + rD.val) * chi ξ (fun t => wordTag u t.1 t.2 + wordTag (u + qD + 1) t.1 t.2) +
          flag (262144 - 22272 ≤ r) * chi ξ (fun t => wordTag (u + 1) t.1 t.2 + wordTag (u + 1 + qD) t.1 t.2) +
          flag (262144 - 22272 ≤ (r + rD.val) % 262144) *
            chi ξ (fun t =>
              let sft : Fin 16384 := if r + rD.val < 262144 then 0 else 1
              wordTag (u + sft) t.1 t.2 + wordTag (u + sft + qD + 1) t.1 t.2) := by
        intro yi
        have h1 : ∀ (P : Prop) (z1 : Fin 7 × Bool → ZMod 2),
            (∑ z0 : Fin 7 × Bool → ZMod 2, flag (P ∧ z0 = z1) * chi ξ z0) = flag P * chi ξ z1 := fun P z1 => by
          rw [Finset.sum_eq_single z1]
          · by_cases hP : P <;> simp [flag, hP]
          · intro z0 _ hz0; rw [flag_false (fun h => hz0 h.2), zero_mul]
          · intro h; exact absurd (Finset.mem_univ z1) h
        simp only [cnt, add_mul, Finset.sum_add_distrib, h1]; rfl
      simp_rw [hpt]
      have heqv := Fintype.expect_equiv (qrEquiv ((v.get R z b i).val : ℤ))
        (fun yi : Word =>
          let u := qWord (-(yi.val : ℤ) - ((v.get R z b i).val : ℤ))
          let r := (rWord (-(yi.val : ℤ) - ((v.get R z b i).val : ℤ))).val
          flag (r + rD.val < 262144) * chi ξ (fun t => wordTag u t.1 t.2 + wordTag (u + qD) t.1 t.2) +
          flag (262144 ≤ r + rD.val) * chi ξ (fun t => wordTag u t.1 t.2 + wordTag (u + qD + 1) t.1 t.2) +
          flag (262144 - 22272 ≤ r) * chi ξ (fun t => wordTag (u + 1) t.1 t.2 + wordTag (u + 1 + qD) t.1 t.2) +
          flag (262144 - 22272 ≤ (r + rD.val) % 262144) *
            chi ξ (fun t =>
              let sft : Fin 16384 := if r + rD.val < 262144 then 0 else 1
              wordTag (u + sft) t.1 t.2 + wordTag (u + sft + qD + 1) t.1 t.2))
        (fun ur : Fin 16384 × Fin 262144 =>
          flag (ur.2.val + rD.val < 262144) * chi ξ (fun t => wordTag ur.1 t.1 t.2 + wordTag (ur.1 + qD) t.1 t.2) +
          flag (262144 ≤ ur.2.val + rD.val) * chi ξ (fun t => wordTag ur.1 t.1 t.2 + wordTag (ur.1 + qD + 1) t.1 t.2) +
          flag (262144 - 22272 ≤ ur.2.val) * chi ξ (fun t => wordTag (ur.1 + 1) t.1 t.2 + wordTag (ur.1 + 1 + qD) t.1 t.2) +
          flag (262144 - 22272 ≤ (ur.2.val + rD.val) % 262144) *
            chi ξ (fun t =>
              let sft : Fin 16384 := if ur.2.val + rD.val < 262144 then 0 else 1
              wordTag (ur.1 + sft) t.1 t.2 + wordTag (ur.1 + sft + qD + 1) t.1 t.2))
        (fun _ => rfl)
      rw [heqv, ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
      have hM0 : (𝔼 u : Fin 16384, chi ξ (fun t => wordTag u t.1 t.2 + wordTag (u + qD) t.1 t.2)) =
          (wordT2Vec 7 qD.val (fun r => pack2 (fun b => ξ (r, b)))).1 := by
        have h := word_T2_walsh_eq qD 0 ξ
        simp only [Fin.val_zero, show (⟨0, by decide⟩ : Fin 16384) = 0 from rfl, add_zero, ↓reduceIte] at h
        exact h
      have hM1 : (𝔼 u : Fin 16384, chi ξ (fun t => wordTag u t.1 t.2 + wordTag (u + qD + 1) t.1 t.2)) =
          (wordT2Vec 7 qD.val (fun r => pack2 (fun b => ξ (r, b)))).2 := by
        have h := word_T2_walsh_eq qD 1 ξ
        simp only [Fin.val_one, one_ne_zero, show (⟨1, by decide⟩ : Fin 16384) = 1 from rfl, ↓reduceIte] at h
        exact h
      have hM0_sh : ∀ sft : Fin 16384,
          (𝔼 u : Fin 16384, chi ξ (fun t => wordTag (u + sft) t.1 t.2 + wordTag (u + sft + qD) t.1 t.2)) =
          (wordT2Vec 7 qD.val (fun r => pack2 (fun b => ξ (r, b)))).1 := fun sft => by
        rw [Fintype.expect_equiv (Equiv.addRight sft)
          (fun u => chi ξ (fun t => wordTag (u + sft) t.1 t.2 + wordTag (u + sft + qD) t.1 t.2))
          (fun u => chi ξ (fun t => wordTag u t.1 t.2 + wordTag (u + qD) t.1 t.2)) (fun _ => rfl)]
        exact hM0
      have hM1_sh : ∀ sft : Fin 16384,
          (𝔼 u : Fin 16384, chi ξ (fun t => wordTag (u + sft) t.1 t.2 + wordTag (u + sft + qD + 1) t.1 t.2)) =
          (wordT2Vec 7 qD.val (fun r => pack2 (fun b => ξ (r, b)))).2 := fun sft => by
        rw [Fintype.expect_equiv (Equiv.addRight sft)
          (fun u => chi ξ (fun t => wordTag (u + sft) t.1 t.2 + wordTag (u + sft + qD + 1) t.1 t.2))
          (fun u => chi ξ (fun t => wordTag u t.1 t.2 + wordTag (u + qD + 1) t.1 t.2)) (fun _ => rfl)]
        exact hM1
      have hinner : ∀ r : Fin 262144,
          (𝔼 u : Fin 16384,
            (flag (r.val + rD.val < 262144) * chi ξ (fun t => wordTag u t.1 t.2 + wordTag (u + qD) t.1 t.2) +
            flag (262144 ≤ r.val + rD.val) * chi ξ (fun t => wordTag u t.1 t.2 + wordTag (u + qD + 1) t.1 t.2) +
            flag (262144 - 22272 ≤ r.val) * chi ξ (fun t => wordTag (u + 1) t.1 t.2 + wordTag (u + 1 + qD) t.1 t.2) +
            flag (262144 - 22272 ≤ (r.val + rD.val) % 262144) *
              chi ξ (fun t =>
                let sft : Fin 16384 := if r.val + rD.val < 262144 then 0 else 1
                wordTag (u + sft) t.1 t.2 + wordTag (u + sft + qD + 1) t.1 t.2))) =
          (flag (r.val + rD.val < 262144) + flag (262144 - 22272 ≤ r.val)) *
            (wordT2Vec 7 qD.val (fun r' => pack2 (fun b => ξ (r', b)))).1 +
          (flag (262144 ≤ r.val + rD.val) + flag (262144 - 22272 ≤ (r.val + rD.val) % 262144)) *
            (wordT2Vec 7 qD.val (fun r' => pack2 (fun b => ξ (r', b)))).2 := by
        intro r
        simp only [Finset.expect_add_distrib, ← Finset.mul_expect, hM0, hM1, hM0_sh 1,
          hM1_sh (if r.val + rD.val < 262144 then 0 else 1)]
        ring
      simp_rw [hinner, Finset.expect_add_distrib, ← Finset.expect_mul]
      have hcnt1 : (𝔼 r : Fin 262144, flag (r.val + rD.val < 262144)) = 1 - p := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
        have h1 : (∑ r : Fin 262144, flag (r.val + rD.val < 262144)) = (262144 - rD.val : ℕ) := by
          have ha : (∑ r : Fin 262144, flag (r.val + rD.val < 262144)) =
              ((Finset.univ.filter (fun r : Fin 262144 => r.val + rD.val < 262144)).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun r _ => by unfold flag; split <;> simp
          rw [ha]
          have hb : (Finset.univ.filter (fun r : Fin 262144 => r.val + rD.val < 262144)).card = 262144 - rD.val := by
            have hbij : (Finset.univ.filter (fun r : Fin 262144 => r.val + rD.val < 262144)) =
                (Finset.univ : Finset (Fin (262144 - rD.val))).image (fun k => ⟨k.val, by have := k.isLt; omega⟩) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun hr => ⟨⟨r.val, by omega⟩, Fin.ext rfl⟩,
                fun ⟨k, hk⟩ => by have := congrArg Fin.val hk; dsimp only at this; have := k.isLt; omega⟩
            rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
              have := congrArg Fin.val h; dsimp only at this; omega)), Finset.card_univ, Fintype.card_fin]
          exact_mod_cast hb
        rw [h1, Nat.cast_sub (le_of_lt rD.isLt)]; push_cast; unfold p; ring
      have hcnt2 : (𝔼 r : Fin 262144, flag (262144 ≤ r.val + rD.val)) = p := by
        have hsum : ∀ r : Fin 262144, flag (r.val + rD.val < 262144) + flag (262144 ≤ r.val + rD.val) = 1 := by
          intro r; by_cases h : r.val + rD.val < 262144
          · rw [flag_true h, flag_false (by omega), add_zero]
          · rw [flag_false h, flag_true (by omega), zero_add]
        have heq : (𝔼 r : Fin 262144, flag (r.val + rD.val < 262144)) +
            (𝔼 r : Fin 262144, flag (262144 ≤ r.val + rD.val)) = 1 := by
          rw [← Finset.expect_add_distrib]
          simp only [hsum, Fintype.expect_const]
        linarith
      have hcnt3 : (𝔼 r : Fin 262144, flag (262144 - 22272 ≤ r.val)) = 87 / 1024 := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
        have h1 : (∑ r : Fin 262144, flag (262144 - 22272 ≤ r.val)) = 22272 := by
          have ha : (∑ r : Fin 262144, flag (262144 - 22272 ≤ r.val)) =
              ((Finset.univ.filter (fun r : Fin 262144 => 239872 ≤ r.val)).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun r _ => by unfold flag; split <;> simp
          rw [ha]
          have hb : (Finset.univ.filter (fun r : Fin 262144 => 239872 ≤ r.val)).card = 22272 := by
            have hbij : (Finset.univ.filter (fun r : Fin 262144 => 239872 ≤ r.val)) =
                (Finset.univ : Finset (Fin 22272)).image (fun k => ⟨239872 + k.val, by have := k.isLt; omega⟩) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun hr => ⟨⟨r.val - 239872, by have := r.isLt; omega⟩, Fin.ext (by dsimp only; omega)⟩,
                fun ⟨k, hk⟩ => by have := congrArg Fin.val hk; dsimp only at this; omega⟩
            rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
              have := congrArg Fin.val h; dsimp only at this; omega)), Finset.card_univ, Fintype.card_fin]
          exact_mod_cast hb
        rw [h1]; norm_num
      have hcnt4 : (𝔼 r : Fin 262144, flag (262144 - 22272 ≤ (r.val + rD.val) % 262144)) = 87 / 1024 := by
        rw [Fintype.expect_equiv (Equiv.addRight rD) _ (fun r : Fin 262144 => flag (262144 - 22272 ≤ r.val))
          (fun r => by simp only [Equiv.coe_addRight, Fin.val_add])]
        exact hcnt3
      simp only [Finset.expect_add_distrib]
      rw [hcnt1, hcnt2, hcnt3, hcnt4]
    have hsum4 : (∑ ξ : Fin 7 × Bool → ZMod 2, |∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0| ^ 4) =
        sym4Val qD.val p := by
      let e7 : (Fin 7 × Bool → ZMod 2) ≃ (Fin 7 → Fin 4) :=
        { toFun := fun ξ r => pack2 (fun b => ξ (r, b))
          invFun := fun η p => unpack2 (η p.1) p.2
          left_inv := fun ξ => by funext ⟨r, b⟩; exact congrFun (unpack2_pack2 (fun b => ξ (r, b))) b
          right_inv := fun η => by funext r; exact pack2_unpack2 (η r) }
      have hrew4 : (∑ ξ : Fin 7 × Bool → ZMod 2, |∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0| ^ 4) =
          ∑ η : Fin 7 → Fin 4, ((1 - p + 87 / 1024) * (wordT2Vec 7 qD.val η).1 +
                                (p + 87 / 1024) * (wordT2Vec 7 qD.val η).2) ^ 4 := by
        rw [Fintype.sum_equiv e7 _ _ (fun ξ => ?_)]
        rw [hwalsh ξ, show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from fun x => by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
        rfl
      rw [hrew4, sym4_word_eq]
      rfl
    rw [hsum4]
    exact le_rfl
  · -- `𝔼 Δ : Space, Ψwid Δ ≤ (235 / 100)^394`
    have hprod := expect_prod_pi (fun (_ : Suffix) (w : Word) =>
      (binScore (qDiff w) ⟨(rDiff w).val / 65536, by have := (rDiff w).isLt; omega⟩ : ℝ) / 64)
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, show switched stock = 394 by rfl]
    refine pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ => by positivity) ?_ 394
    -- Map `Word ≃ Fin 16384 × Fin 4 × Fin 65536` via `(w / 262144, (w % 262144) / 65536, w % 65536)`
    let splitWord : Word ≃ (Fin 16384 × Fin 4) × Fin 65536 :=
      { toFun := fun w => ((qDiff w, ⟨(rDiff w).val / 65536, by have := (rDiff w).isLt; omega⟩),
                           ⟨w.val % 65536, Nat.mod_lt _ (by decide)⟩)
        invFun := fun p => ⟨262144 * p.1.1.val + 65536 * p.1.2.val + p.2.val, by
          have := p.1.1.isLt; have := p.1.2.isLt; have := p.2.isLt; omega⟩
        left_inv := fun w => Fin.ext (by dsimp only [qDiff, rDiff]; omega)
        right_inv := fun ⟨⟨q, b⟩, rem⟩ => by
          have := q.isLt; have := b.isLt; have := rem.isLt
          refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Fin.ext ?_) <;>
            dsimp only [qDiff, rDiff] <;> omega }
    have heqv := Fintype.expect_equiv splitWord
      (fun w : Word => (binScore (qDiff w) ⟨(rDiff w).val / 65536, by have := (rDiff w).isLt; omega⟩ : ℝ) / 64)
      (fun p : (Fin 16384 × Fin 4) × Fin 65536 => (binScore p.1.1 p.1.2 : ℝ) / 64)
      (fun _ => rfl)
    rw [heqv, ← Finset.univ_product_univ, Finset.expect_product]
    simp only [Fintype.expect_const]
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat]
    have hsum_eq : (∑ q : Fin 16384, (∑ b : Fin 4, (binScore q b : ℝ) / 64) / 4) / 16384 =
        (totalCase4Sym4Aux 6 : ℝ) / (4 * 16384 * 64) := by
      have hs : (∑ q : Fin 16384, ∑ b : Fin 4, (binScore q b : ℝ)) = (totalCase4Sym4Aux 6 : ℝ) := by
        rw [totalCase4Sym4_eq_sum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← sum_binScore q, Nat.cast_sum]
      simp_rw [← Finset.sum_div, div_div]
      rw [hs]; ring
    rw [hsum_eq, div_le_div_iff₀ (by norm_num) (by norm_num)]
    exact_mod_cast cert_case4_sym4

/-! ## Section 4: Hockey-Stick telescoping LF graph sum (`≤ 4 * (1 / 2^e)`) -/

/-- Pure `ℕ` kernel certificates for the 5 LF categories across the entire graph (`35 ≤ e ∧ b + 8*e ≤ 3368`). -/
private theorem cert_lf_case4_nat :
    2 ^ 160 * 144 ^ 8 * 235 ^ 1576 ≤ 3 ^ 8 * 2 ^ 2148 * 100 ^ 1576 := by
  decide +kernel

private theorem cert_lf_case4_rat :
    (2 : ℚ) ^ 160 * 144 ^ 8 * (235 / 100 : ℚ) ^ 1576 ≤ 3 ^ 8 * 2 ^ 2148 := by
  rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
  exact_mod_cast cert_lf_case4_nat

private theorem cert_lf_loop0_nat :
    16 * (2 ^ 45 * 7) ^ 2 * 3 ^ 2428 * 1198 ^ 394 ≤ 4 ^ 2428 * 1024 ^ 394 := by
  decide +kernel

private theorem cert_lf_loop0_rat :
    ((2 : ℚ) ^ 45 * 7) ^ 2 * (3 / 4 : ℚ) ^ 2428 * (1198 / 1024 : ℚ) ^ 394 ≤ 1 / 16 := by
  rw [div_pow, div_pow, le_div_iff₀ (by positivity)]
  have h : ((16 * (2 ^ 45 * 7) ^ 2 * 3 ^ 2428 * 1198 ^ 394 : ℕ) : ℚ) ≤
      ((4 ^ 2428 * 1024 ^ 394 : ℕ) : ℚ) := Nat.cast_le.mpr cert_lf_loop0_nat
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [show ((2 : ℚ) ^ 45 * 7) ^ 2 * (3 ^ 2428 / 4 ^ 2428) * (1198 ^ 394 / 1024 ^ 394) * 16 =
      (16 * ((2 : ℚ) ^ 45 * 7) ^ 2 * 3 ^ 2428 * 1198 ^ 394) / (4 ^ 2428 * 1024 ^ 394) by ring]
  exact (div_le_one (by positivity)).mpr h

private theorem cert_lf_r1_nat :
    16 * (2 ^ 45 * 7) ^ 2 * 3 ^ 2428 * 1111 ^ 394 ≤ 4 ^ 2428 * 1024 ^ 394 := by
  decide +kernel

private theorem cert_lf_r1_rat :
    ((2 : ℚ) ^ 45 * 7) ^ 2 * (3 / 4 : ℚ) ^ 2428 * (1111 / 1024 : ℚ) ^ 394 ≤ 1 / 16 := by
  rw [div_pow, div_pow, le_div_iff₀ (by positivity)]
  have h : ((16 * (2 ^ 45 * 7) ^ 2 * 3 ^ 2428 * 1111 ^ 394 : ℕ) : ℚ) ≤
      ((4 ^ 2428 * 1024 ^ 394 : ℕ) : ℚ) := Nat.cast_le.mpr cert_lf_r1_nat
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [show ((2 : ℚ) ^ 45 * 7) ^ 2 * (3 ^ 2428 / 4 ^ 2428) * (1111 ^ 394 / 1024 ^ 394) * 16 =
      (16 * ((2 : ℚ) ^ 45 * 7) ^ 2 * 3 ^ 2428 * 1111 ^ 394) / (4 ^ 2428 * 1024 ^ 394) by ring]
  exact (div_le_one (by positivity)).mpr h

private theorem cert_lf_case3_nat :
    16 * (2 ^ 45 * 9) ^ 2 * 4 ^ 2428 * (1285 * 120 ^ 3) ^ 394 ≤ 5 ^ 2428 * (1024 * 100 ^ 3) ^ 394 := by
  decide +kernel

private theorem cert_lf_case3_rat :
    ((2 : ℚ) ^ 45 * 9) ^ 2 * (4 / 5 : ℚ) ^ 2428 * ((1285 / 1024 : ℚ) * (120 / 100 : ℚ) ^ 3) ^ 394 ≤ 1 / 16 := by
  rw [div_pow, div_pow, div_mul_div_comm, div_pow, le_div_iff₀ (by positivity)]
  have h : ((16 * (2 ^ 45 * 9) ^ 2 * 4 ^ 2428 * (1285 * 120 ^ 3) ^ 394 : ℕ) : ℚ) ≤
      ((5 ^ 2428 * (1024 * 100 ^ 3) ^ 394 : ℕ) : ℚ) := Nat.cast_le.mpr cert_lf_case3_nat
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [show ((2 : ℚ) ^ 45 * 9) ^ 2 * (4 ^ 2428 / 5 ^ 2428) * ((1285 * 120 ^ 3) ^ 394 / (1024 * 100 ^ 3) ^ 394) * 16 =
      (16 * ((2 : ℚ) ^ 45 * 9) ^ 2 * 4 ^ 2428 * (1285 * 120 ^ 3) ^ 394) / (5 ^ 2428 * (1024 * 100 ^ 3) ^ 394) by ring]
  exact (div_le_one (by positivity)).mpr h

private theorem cert_lf_r3_nat :
    16 * (2 ^ 45 * 9 ^ 3) ^ 2 * 4 ^ 2428 * (1285 * 135 ^ 3) ^ 394 ≤ 5 ^ 2428 * (1024 * 100 ^ 3) ^ 394 := by
  decide +kernel

private theorem cert_lf_r3_rat :
    ((2 : ℚ) ^ 45 * 9 ^ 3) ^ 2 * (4 / 5 : ℚ) ^ 2428 * ((1285 / 1024 : ℚ) * (135 / 100 : ℚ) ^ 3) ^ 394 ≤ 1 / 16 := by
  rw [div_pow, div_pow, div_mul_div_comm, div_pow, le_div_iff₀ (by positivity)]
  have h : ((16 * (2 ^ 45 * 9 ^ 3) ^ 2 * 4 ^ 2428 * (1285 * 135 ^ 3) ^ 394 : ℕ) : ℚ) ≤
      ((5 ^ 2428 * (1024 * 100 ^ 3) ^ 394 : ℕ) : ℚ) := Nat.cast_le.mpr cert_lf_r3_nat
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [show ((2 : ℚ) ^ 45 * 9 ^ 3) ^ 2 * (4 ^ 2428 / 5 ^ 2428) * ((1285 * 135 ^ 3) ^ 394 / (1024 * 100 ^ 3) ^ 394) * 16 =
      (16 * ((2 : ℚ) ^ 45 * 9 ^ 3) ^ 2 * 4 ^ 2428 * (1285 * 135 ^ 3) ^ 394) / (5 ^ 2428 * (1024 * 100 ^ 3) ^ 394) by ring]
  exact (div_le_one (by positivity)).mpr h

/-- Elementary geometric Hockey-Stick partial sums on `Finset.range x`:
- `deg 1`: `∑_{n=0}^{x-1} r^(n+1) ≤ r / (1 - r)`
- `deg 2`: `∑_{n=0}^{x-1} n * r^(n+1) ≤ (r / (1 - r))^2`
- `deg 3`: `∑_{n=0}^{x-1} (n * (n - 1) / 2) * r^(n+1) ≤ (r / (1 - r))^3`. -/
private theorem geom_deg1_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (x : ℕ) :
    (∑ n ∈ Finset.range x, r ^ (n + 1)) ≤ r / (1 - r) := by
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h1]
  induction x with
  | zero => simp [hr0]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul]
    have hdiff : (∑ k ∈ Finset.range n, r ^ (k + 1)) * (1 - r) = r - r ^ (n + 1) := by
      clear ih
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, add_mul, ihm, pow_succ]; ring
    rw [hdiff]
    have hnn : 0 ≤ r ^ (n + 1) * r := mul_nonneg (pow_nonneg hr0 _) hr0
    linarith

private theorem geom_deg2_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (x : ℕ) :
    (∑ n ∈ Finset.range x, (n : ℝ) * r ^ (n + 1)) ≤ (r / (1 - r)) ^ 2 := by
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have hdiff : (∑ n ∈ Finset.range x, (n : ℝ) * r ^ (n + 1)) * (1 - r) ≤
      r * (∑ n ∈ Finset.range x, r ^ (n + 1)) := by
    induction x with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, mul_add]
      have hid : (∑ n ∈ Finset.range m, (n : ℝ) * r ^ (n + 1)) * (1 - r) =
          r * (∑ n ∈ Finset.range m, r ^ (n + 1)) - (m : ℝ) * r ^ (m + 1) := by
        clear ih
        induction m with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, ihk, mul_add]
          push_cast; rw [pow_succ]; ring
      rw [hid]
      have hnn : 0 ≤ ((m : ℝ) + 1) * (r ^ (m + 1) * r) := by positivity
      linarith
  calc ∑ n ∈ Finset.range x, (n : ℝ) * r ^ (n + 1)
      ≤ (r * ∑ n ∈ Finset.range x, r ^ (n + 1)) / (1 - r) := (le_div_iff₀ h1).mpr hdiff
    _ ≤ (r * (r / (1 - r))) / (1 - r) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (geom_deg1_le hr0 hr1 x) hr0) h1.le
    _ = (r / (1 - r)) ^ 2 := by ring

private theorem geom_deg3_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (x : ℕ) :
    (∑ n ∈ Finset.range x, ((Nat.choose n 2 : ℕ) : ℝ) * r ^ (n + 1)) ≤ (r / (1 - r)) ^ 3 := by
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have hid : ∀ m : ℕ,
      (∑ n ∈ Finset.range m, ((Nat.choose n 2 : ℕ) : ℝ) * r ^ (n + 1)) * (1 - r) =
      r * (∑ n ∈ Finset.range m, (n : ℝ) * r ^ (n + 1)) -
        ((Nat.choose m 2 : ℕ) : ℝ) * r ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, ihk, mul_add]
      have hch : (Nat.choose (k + 1) 2 : ℝ) = (Nat.choose k 2 : ℝ) + (k : ℝ) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
      rw [hch, pow_succ]; ring
  have hdiff : (∑ n ∈ Finset.range x, ((Nat.choose n 2 : ℕ) : ℝ) * r ^ (n + 1)) * (1 - r) ≤
      r * (∑ n ∈ Finset.range x, (n : ℝ) * r ^ (n + 1)) := by
    rw [hid x]; linarith [mul_nonneg (Nat.cast_nonneg (Nat.choose x 2)) (pow_nonneg hr0 (x + 1))]
  calc ∑ n ∈ Finset.range x, ((Nat.choose n 2 : ℕ) : ℝ) * r ^ (n + 1)
      ≤ (r * ∑ n ∈ Finset.range x, (n : ℝ) * r ^ (n + 1)) / (1 - r) := (le_div_iff₀ h1).mpr hdiff
    _ ≤ (r * (r / (1 - r)) ^ 2) / (1 - r) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (geom_deg2_le hr0 hr1 x) hr0) h1.le
    _ = (r / (1 - r)) ^ 3 := by ring

/-- Hockey-Stick interval dominance for degrees `0, 1, 2, 3` on `[x, x + d)` (`d ≥ 1`, `0 ≤ r ≤ 1`):
- `1 * r^(x+d) ≤ ∑_{n=x}^{x+d-1} r^(n+1)`
- `d * r^(x+d) ≤ ∑_{n=x}^{x+d-1} r^(n+1)`
- `C(d, 2) * r^(x+d) ≤ ∑_{n=x}^{x+d-1} n * r^(n+1)`
- `C(d, 3) * r^(x+d) ≤ ∑_{n=x}^{x+d-1} C(n, 2) * r^(n+1)`. -/
private theorem hockey_deg1 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x d : ℕ) :
    (d : ℝ) * r ^ (x + d) ≤ ∑ n ∈ Finset.range (x + d), r ^ (n + 1) - ∑ n ∈ Finset.range x, r ^ (n + 1) := by
  rw [Finset.sum_range_add, add_sub_cancel_left]
  calc (d : ℝ) * r ^ (x + d) = ∑ _j ∈ Finset.range d, r ^ (x + d) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range d, r ^ (x + j + 1) :=
        Finset.sum_le_sum fun j hj => pow_le_pow_of_le_one hr0 hr1 (by have := Finset.mem_range.mp hj; omega)

private theorem hockey_deg2 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x d : ℕ) :
    ((Nat.choose d 2 : ℕ) : ℝ) * r ^ (x + d) ≤
      ∑ n ∈ Finset.range (x + d), (n : ℝ) * r ^ (n + 1) - ∑ n ∈ Finset.range x, (n : ℝ) * r ^ (n + 1) := by
  rw [Finset.sum_range_add, add_sub_cancel_left]
  have hsum_j : ∑ j ∈ Finset.range d, (j : ℝ) = (Nat.choose d 2 : ℝ) := by
    induction d with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
  calc ((Nat.choose d 2 : ℕ) : ℝ) * r ^ (x + d)
      = ∑ j ∈ Finset.range d, (j : ℝ) * r ^ (x + d) := by rw [← Finset.sum_mul, hsum_j]
    _ ≤ ∑ j ∈ Finset.range d, ((x + j : ℕ) : ℝ) * r ^ (x + j + 1) :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul (by exact_mod_cast (by omega : j ≤ x + j))
            (pow_le_pow_of_le_one hr0 hr1 (by have := Finset.mem_range.mp hj; omega))
            (pow_nonneg hr0 _) (by positivity)

private theorem hockey_deg3 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x d : ℕ) :
    ((Nat.choose d 3 : ℕ) : ℝ) * r ^ (x + d) ≤
      ∑ n ∈ Finset.range (x + d), ((Nat.choose n 2 : ℕ) : ℝ) * r ^ (n + 1) -
      ∑ n ∈ Finset.range x, ((Nat.choose n 2 : ℕ) : ℝ) * r ^ (n + 1) := by
  rw [Finset.sum_range_add, add_sub_cancel_left]
  have hsum_j : ∑ j ∈ Finset.range d, ((Nat.choose j 2 : ℕ) : ℝ) = (Nat.choose d 3 : ℝ) := by
    induction d with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]; push_cast; ring
  calc ((Nat.choose d 3 : ℕ) : ℝ) * r ^ (x + d)
      = ∑ j ∈ Finset.range d, ((Nat.choose j 2 : ℕ) : ℝ) * r ^ (x + d) := by rw [← Finset.sum_mul, hsum_j]
    _ ≤ ∑ j ∈ Finset.range d, ((Nat.choose (x + j) 2 : ℕ) : ℝ) * r ^ (x + j + 1) :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul (by exact_mod_cast Nat.choose_le_choose 2 (by omega : j ≤ x + j))
            (pow_le_pow_of_le_one hr0 hr1 (by have := Finset.mem_range.mp hj; omega))
            (pow_nonneg hr0 _) (by positivity)

/-- Per-vertex LF cost across all 5 categories at a group of size `d` over base `w`. -/
def lfVertexCost (w d : ℕ) : ℝ :=
  2 ^ 10 * Real.sqrt ((3 / 4 : ℝ) ^ (5516 - w) * (1198 / 1024 : ℝ) ^ 394) +
  (d : ℝ) * (2 ^ 10 * Real.sqrt ((3 / 4 : ℝ) ^ (5516 - w) * (1111 / 1024 : ℝ) ^ 394)) +
  (d : ℝ) * (2 ^ 10 * Real.sqrt ((4 / 5 : ℝ) ^ (5516 - w) * ((1285 / 1024 : ℝ) * (120 / 100 : ℝ) ^ 3) ^ 394)) +
  ((Nat.choose d 2 : ℕ) : ℝ) * (2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - w) * (235 / 100 : ℝ) ^ 394)) +
  ((Nat.choose d 3 : ℕ) : ℝ) * (2 ^ 10 * Real.sqrt ((4 / 5 : ℝ) ^ (5516 - w) * ((1285 / 1024 : ℝ) * (135 / 100 : ℝ) ^ 3) ^ 394))

/-- Telescoping LF potential at remaining slack `x` (`0 ≤ x ≤ b`). -/
def lfPotential (b x : ℕ) : ℝ :=
  let r34 := Real.sqrt (3 / 4)
  let r45 := Real.sqrt (4 / 5)
  let r8 := Real.sqrt (qrt (1 / 2))
  let cLoop0 := 2 ^ 10 * Real.sqrt ((3 / 4 : ℝ) ^ (5516 - b) * (1198 / 1024 : ℝ) ^ 394)
  let cR1 := 2 ^ 10 * Real.sqrt ((3 / 4 : ℝ) ^ (5516 - b) * (1111 / 1024 : ℝ) ^ 394)
  let cCase3 := 2 ^ 10 * Real.sqrt ((4 / 5 : ℝ) ^ (5516 - b) * ((1285 / 1024 : ℝ) * (120 / 100 : ℝ) ^ 3) ^ 394)
  let cCase4 := 2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - b) * (235 / 100 : ℝ) ^ 394)
  let cR3 := 2 ^ 10 * Real.sqrt ((4 / 5 : ℝ) ^ (5516 - b) * ((1285 / 1024 : ℝ) * (135 / 100 : ℝ) ^ 3) ^ 394)
  cLoop0 * (∑ n ∈ Finset.range x, r34 ^ (n + 1)) +
  cR1 * (∑ n ∈ Finset.range x, r34 ^ (n + 1)) +
  cCase3 * (∑ n ∈ Finset.range x, r45 ^ (n + 1)) +
  cCase4 * (∑ n ∈ Finset.range x, (n : ℝ) * r8 ^ (n + 1)) +
  cR3 * (∑ n ∈ Finset.range x, ((Nat.choose n 2 : ℕ) : ℝ) * r45 ^ (n + 1))

theorem lfPotential_nonneg (b x : ℕ) : 0 ≤ lfPotential b x := by
  unfold lfPotential
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_ <;>
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

/-- Telescoping step: `lfVertexCost (b - (x + d)) d ≤ lfPotential b (x + d) - lfPotential b x`
for `1 ≤ d` and `x + d ≤ b ≤ 5516`. -/
theorem lfVertexCost_le_potential_diff {b x d : ℕ} (hd : 1 ≤ d) (hxb : x + d ≤ b) (hb : b ≤ 5516) :
    lfVertexCost (b - (x + d)) d ≤ lfPotential b (x + d) - lfPotential b x := by
  have hsqrt_pow : ∀ (B : ℝ) (n : ℕ), 0 ≤ B → Real.sqrt (B ^ n) = (Real.sqrt B) ^ n := by
    intro B n hB
    induction n with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hB _), ih]
  have hsplit_sqrt : ∀ (B M : ℝ), 0 ≤ B → 0 ≤ M →
      Real.sqrt (B ^ (5516 - (b - (x + d))) * M) =
      Real.sqrt (B ^ (5516 - b) * M) * (Real.sqrt B) ^ (x + d) := by
    intro B M hB hM
    rw [show 5516 - (b - (x + d)) = (5516 - b) + (x + d) by omega, pow_add, mul_right_comm,
        Real.sqrt_mul (mul_nonneg (pow_nonneg hB _) hM), hsqrt_pow B (x + d) hB]
  have h34_0 : (0 : ℝ) ≤ Real.sqrt (3 / 4) := Real.sqrt_nonneg _
  have h34_1 : Real.sqrt (3 / 4) ≤ 1 := by rw [Real.sqrt_le_one]; norm_num
  have h45_0 : (0 : ℝ) ≤ Real.sqrt (4 / 5) := Real.sqrt_nonneg _
  have h45_1 : Real.sqrt (4 / 5) ≤ 1 := by rw [Real.sqrt_le_one]; norm_num
  have h8_0 : (0 : ℝ) ≤ Real.sqrt (qrt (1 / 2)) := Real.sqrt_nonneg _
  have h8_1 : Real.sqrt (qrt (1 / 2)) ≤ 1 := by rw [Real.sqrt_le_one]; exact qrt_half_lt_one
  unfold lfVertexCost lfPotential
  rw [hsplit_sqrt (3 / 4) ((1198 / 1024 : ℝ) ^ 394) (by norm_num) (by positivity),
      hsplit_sqrt (3 / 4) ((1111 / 1024 : ℝ) ^ 394) (by norm_num) (by positivity),
      hsplit_sqrt (4 / 5) (((1285 / 1024 : ℝ) * (120 / 100 : ℝ) ^ 3) ^ 394) (by norm_num) (by positivity),
      hsplit_sqrt (qrt (1 / 2)) ((235 / 100 : ℝ) ^ 394) (qrt_nonneg _) (by positivity),
      hsplit_sqrt (4 / 5) (((1285 / 1024 : ℝ) * (135 / 100 : ℝ) ^ 3) ^ 394) (by norm_num) (by positivity)]
  have h1 : 2 ^ 10 * (Real.sqrt ((3 / 4 : ℝ) ^ (5516 - b) * (1198 / 1024 : ℝ) ^ 394) * Real.sqrt (3 / 4) ^ (x + d)) ≤
      2 ^ 10 * Real.sqrt ((3 / 4 : ℝ) ^ (5516 - b) * (1198 / 1024 : ℝ) ^ 394) *
        (∑ n ∈ Finset.range (x + d), Real.sqrt (3 / 4) ^ (n + 1) - ∑ n ∈ Finset.range x, Real.sqrt (3 / 4) ^ (n + 1)) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hle1 : (1 : ℝ) * Real.sqrt (3 / 4) ^ (x + d) ≤ (d : ℝ) * Real.sqrt (3 / 4) ^ (x + d) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (pow_nonneg h34_0 _)
    simpa only [one_mul] using hle1.trans (hockey_deg1 h34_0 h34_1 x d)
  have h2 : (d : ℝ) * (2 ^ 10 * (Real.sqrt ((3 / 4 : ℝ) ^ (5516 - b) * (1111 / 1024 : ℝ) ^ 394) * Real.sqrt (3 / 4) ^ (x + d))) ≤
      2 ^ 10 * Real.sqrt ((3 / 4 : ℝ) ^ (5516 - b) * (1111 / 1024 : ℝ) ^ 394) *
        (∑ n ∈ Finset.range (x + d), Real.sqrt (3 / 4) ^ (n + 1) - ∑ n ∈ Finset.range x, Real.sqrt (3 / 4) ^ (n + 1)) := by
    calc _ = 2 ^ 10 * Real.sqrt ((3 / 4 : ℝ) ^ (5516 - b) * (1111 / 1024 : ℝ) ^ 394) * ((d : ℝ) * Real.sqrt (3 / 4) ^ (x + d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hockey_deg1 h34_0 h34_1 x d) (by positivity)
  have h3 : (d : ℝ) * (2 ^ 10 * (Real.sqrt ((4 / 5 : ℝ) ^ (5516 - b) * ((1285 / 1024 : ℝ) * (120 / 100 : ℝ) ^ 3) ^ 394) * Real.sqrt (4 / 5) ^ (x + d))) ≤
      2 ^ 10 * Real.sqrt ((4 / 5 : ℝ) ^ (5516 - b) * ((1285 / 1024 : ℝ) * (120 / 100 : ℝ) ^ 3) ^ 394) *
        (∑ n ∈ Finset.range (x + d), Real.sqrt (4 / 5) ^ (n + 1) - ∑ n ∈ Finset.range x, Real.sqrt (4 / 5) ^ (n + 1)) := by
    calc _ = 2 ^ 10 * Real.sqrt ((4 / 5 : ℝ) ^ (5516 - b) * ((1285 / 1024 : ℝ) * (120 / 100 : ℝ) ^ 3) ^ 394) * ((d : ℝ) * Real.sqrt (4 / 5) ^ (x + d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hockey_deg1 h45_0 h45_1 x d) (by positivity)
  have h4 : ((Nat.choose d 2 : ℕ) : ℝ) * (2 ^ 20 * (Real.sqrt ((qrt (1 / 2)) ^ (5516 - b) * (235 / 100 : ℝ) ^ 394) * Real.sqrt (qrt (1 / 2)) ^ (x + d))) ≤
      2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - b) * (235 / 100 : ℝ) ^ 394) *
        (∑ n ∈ Finset.range (x + d), (n : ℝ) * Real.sqrt (qrt (1 / 2)) ^ (n + 1) -
         ∑ n ∈ Finset.range x, (n : ℝ) * Real.sqrt (qrt (1 / 2)) ^ (n + 1)) := by
    calc _ = 2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - b) * (235 / 100 : ℝ) ^ 394) *
            (((Nat.choose d 2 : ℕ) : ℝ) * Real.sqrt (qrt (1 / 2)) ^ (x + d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hockey_deg2 h8_0 h8_1 x d) (by positivity)
  have h5 : ((Nat.choose d 3 : ℕ) : ℝ) * (2 ^ 10 * (Real.sqrt ((4 / 5 : ℝ) ^ (5516 - b) * ((1285 / 1024 : ℝ) * (135 / 100 : ℝ) ^ 3) ^ 394) * Real.sqrt (4 / 5) ^ (x + d))) ≤
      2 ^ 10 * Real.sqrt ((4 / 5 : ℝ) ^ (5516 - b) * ((1285 / 1024 : ℝ) * (135 / 100 : ℝ) ^ 3) ^ 394) *
        (∑ n ∈ Finset.range (x + d), ((Nat.choose n 2 : ℕ) : ℝ) * Real.sqrt (4 / 5) ^ (n + 1) -
         ∑ n ∈ Finset.range x, ((Nat.choose n 2 : ℕ) : ℝ) * Real.sqrt (4 / 5) ^ (n + 1)) := by
    calc _ = 2 ^ 10 * Real.sqrt ((4 / 5 : ℝ) ^ (5516 - b) * ((1285 / 1024 : ℝ) * (135 / 100 : ℝ) ^ 3) ^ 394) *
            (((Nat.choose d 3 : ℕ) : ℝ) * Real.sqrt (4 / 5) ^ (x + d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hockey_deg3 h45_0 h45_1 x d) (by positivity)
  linarith

/-- Global LF potential ceiling: for ALL `35 ≤ e` and `b + 8 * e ≤ 3368`,
`lfPotential b x ≤ 4 * (1 / 2 ^ e)` for every `x : ℕ`! -/
theorem lfPotential_le_four {b e x : ℕ} (he : 35 ≤ e) (hbe : b + 8 * e ≤ 3368) :
    lfPotential b x ≤ 4 * (1 / (2 : ℝ) ^ e) := by
  have hsqrt_lt1 : ∀ {r : ℝ}, 0 ≤ r → r < 1 → Real.sqrt r < 1 := fun hr0 hr1 => by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hr0 hr1
  have hr34_lt : Real.sqrt (3 / 4) < 1 := hsqrt_lt1 (by norm_num) (by norm_num)
  have hr45_lt : Real.sqrt (4 / 5) < 1 := hsqrt_lt1 (by norm_num) (by norm_num)
  have hr8_lt : Real.sqrt (qrt (1 / 2)) < 1 :=
    hsqrt_lt1 (qrt_nonneg _) (hsqrt_lt1 (Real.sqrt_nonneg _) (hsqrt_lt1 (by norm_num) (by norm_num)))
  -- Rational upper bounds on `r / (1 - r)` for `r34`, `r45`, `r8`:
  have hhs34 : Real.sqrt (3 / 4) / (1 - Real.sqrt (3 / 4)) ≤ 7 := by
    rw [div_le_iff₀ (sub_pos.mpr hr34_lt)]
    have h8 : 8 * Real.sqrt (3 / 4) ≤ 7 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hhs45 : Real.sqrt (4 / 5) / (1 - Real.sqrt (4 / 5)) ≤ 9 := by
    rw [div_le_iff₀ (sub_pos.mpr hr45_lt)]
    have h10 : 10 * Real.sqrt (4 / 5) ≤ 9 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hhs8 : Real.sqrt (qrt (1 / 2)) / (1 - Real.sqrt (qrt (1 / 2))) ≤ 12 := by
    rw [div_le_iff₀ (sub_pos.mpr hr8_lt)]
    have h13 : 13 * Real.sqrt (qrt (1 / 2)) ≤ 12 := by
      have hpow8 : (13 * Real.sqrt (qrt (1 / 2))) ^ 8 ≤ (12 : ℝ) ^ 8 := by
        have hr8 : (Real.sqrt (qrt (1 / 2))) ^ 8 = 1 / 2 := by
          rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt (qrt_nonneg _), qrt_pow_four (by norm_num)]
        rw [mul_pow, hr8]; norm_num
      by_contra hlt; push Not at hlt
      have : (12 : ℝ) ^ 8 < (13 * Real.sqrt (qrt (1 / 2))) ^ 8 :=
        pow_lt_pow_left₀ hlt (by norm_num) (by decide)
      linarith
    linarith
  -- Helper for `B ∈ {3/4, 4/5}`: `2^e * 2^10 * √(B^(5516-b) * M^394) * K ≤ 1/4`
  have hbound_sq : ∀ {B M K : ℝ}, 0 ≤ B → B ≤ 1 → 0 ≤ M → 0 ≤ K →
      2 * B ^ 4 ≤ 1 →
      ((2 : ℝ) ^ 45 * K) ^ 2 * B ^ 2428 * M ^ 394 ≤ 1 / 16 →
      2 ^ 10 * Real.sqrt (B ^ (5516 - b) * M ^ 394) * K ≤ (1 / 4 : ℝ) * (1 / (2 : ℝ) ^ e) := by
    intro B M K hB0 hB1 hM0 hK0 h2B hrat
    have hexp : 2428 + 8 * (e - 35) ≤ 5516 - b := by omega
    have hpowB : B ^ (5516 - b) ≤ B ^ 2428 * (B ^ 4) ^ (2 * (e - 35)) := by
      calc B ^ (5516 - b) ≤ B ^ (2428 + 8 * (e - 35)) := pow_le_pow_of_le_one hB0 hB1 hexp
        _ = B ^ 2428 * B ^ (4 * (2 * (e - 35))) := by rw [pow_add, show 8 * (e - 35) = 4 * (2 * (e - 35)) by omega]
        _ = B ^ 2428 * (B ^ 4) ^ (2 * (e - 35)) := by rw [pow_mul]
    have h2e : (2 : ℝ) ^ (2 * (e - 35)) * (B ^ 4) ^ (2 * (e - 35)) ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by norm_num) (pow_nonneg hB0 4)) h2B
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (pow_nonneg hB0 _) (pow_nonneg hM0 _)),
        mul_pow, one_div_pow, show (1 : ℝ) / 4 ^ 2 = 1 / 16 by norm_num,
        one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
    have hpow2 : ((2 : ℝ) ^ e) ^ 2 = (2 : ℝ) ^ 70 * (2 : ℝ) ^ (2 * (e - 35)) := by
      rw [← pow_mul, ← pow_add, show e * 2 = 70 + 2 * (e - 35) by omega]
    calc ((2 : ℝ) ^ 10) ^ 2 * (B ^ (5516 - b) * M ^ 394) * K ^ 2 * ((2 : ℝ) ^ e) ^ 2
        = ((2 : ℝ) ^ 45 * K) ^ 2 * M ^ 394 * (B ^ (5516 - b) * (2 : ℝ) ^ (2 * (e - 35))) := by
            rw [hpow2]; ring
      _ ≤ ((2 : ℝ) ^ 45 * K) ^ 2 * M ^ 394 * (B ^ 2428 * ((2 : ℝ) ^ (2 * (e - 35)) * (B ^ 4) ^ (2 * (e - 35)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc B ^ (5516 - b) * (2 : ℝ) ^ (2 * (e - 35))
                ≤ (B ^ 2428 * (B ^ 4) ^ (2 * (e - 35))) * (2 : ℝ) ^ (2 * (e - 35)) :=
                  mul_le_mul_of_nonneg_right hpowB (by positivity)
              _ = _ := by ring
      _ ≤ ((2 : ℝ) ^ 45 * K) ^ 2 * M ^ 394 * (B ^ 2428 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2e (pow_nonneg hB0 _)) (by positivity)
      _ = ((2 : ℝ) ^ 45 * K) ^ 2 * B ^ 2428 * M ^ 394 := by ring
      _ ≤ 1 / 16 := hrat
  -- Bound each of the 5 terms of `lfPotential b x`
  have hcast_loop0 : ((2 : ℝ) ^ 45 * 7) ^ 2 * (3 / 4 : ℝ) ^ 2428 * (1198 / 1024 : ℝ) ^ 394 ≤ 1 / 16 := by
    have h := (Rat.cast_le (K := ℝ)).mpr cert_lf_loop0_rat
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  have hcast_r1 : ((2 : ℝ) ^ 45 * 7) ^ 2 * (3 / 4 : ℝ) ^ 2428 * (1111 / 1024 : ℝ) ^ 394 ≤ 1 / 16 := by
    have h := (Rat.cast_le (K := ℝ)).mpr cert_lf_r1_rat
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  have hcast_case3 : ((2 : ℝ) ^ 45 * 9) ^ 2 * (4 / 5 : ℝ) ^ 2428 * ((1285 / 1024 : ℝ) * (120 / 100 : ℝ) ^ 3) ^ 394 ≤ 1 / 16 := by
    have h := (Rat.cast_le (K := ℝ)).mpr cert_lf_case3_rat
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  have hcast_r3 : ((2 : ℝ) ^ 45 * 9 ^ 3) ^ 2 * (4 / 5 : ℝ) ^ 2428 * ((1285 / 1024 : ℝ) * (135 / 100 : ℝ) ^ 3) ^ 394 ≤ 1 / 16 := by
    have h := (Rat.cast_le (K := ℝ)).mpr cert_lf_r3_rat
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  have ht1 : 2 ^ 10 * Real.sqrt ((3 / 4 : ℝ) ^ (5516 - b) * (1198 / 1024 : ℝ) ^ 394) *
      (∑ n ∈ Finset.range x, Real.sqrt (3 / 4) ^ (n + 1)) ≤ (1 / 4 : ℝ) * (1 / (2 : ℝ) ^ e) :=
    (mul_le_mul_of_nonneg_left ((geom_deg1_le (Real.sqrt_nonneg _) hr34_lt x).trans hhs34) (by positivity)).trans
      (hbound_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcast_loop0)
  have ht2 : 2 ^ 10 * Real.sqrt ((3 / 4 : ℝ) ^ (5516 - b) * (1111 / 1024 : ℝ) ^ 394) *
      (∑ n ∈ Finset.range x, Real.sqrt (3 / 4) ^ (n + 1)) ≤ (1 / 4 : ℝ) * (1 / (2 : ℝ) ^ e) :=
    (mul_le_mul_of_nonneg_left ((geom_deg1_le (Real.sqrt_nonneg _) hr34_lt x).trans hhs34) (by positivity)).trans
      (hbound_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcast_r1)
  have ht3 : 2 ^ 10 * Real.sqrt ((4 / 5 : ℝ) ^ (5516 - b) * ((1285 / 1024 : ℝ) * (120 / 100 : ℝ) ^ 3) ^ 394) *
      (∑ n ∈ Finset.range x, Real.sqrt (4 / 5) ^ (n + 1)) ≤ (1 / 4 : ℝ) * (1 / (2 : ℝ) ^ e) :=
    (mul_le_mul_of_nonneg_left ((geom_deg1_le (Real.sqrt_nonneg _) hr45_lt x).trans hhs45) (by positivity)).trans
      (hbound_sq (by norm_num) (by norm_num) (by positivity) (by norm_num) (by norm_num) hcast_case3)
  have ht5 : 2 ^ 10 * Real.sqrt ((4 / 5 : ℝ) ^ (5516 - b) * ((1285 / 1024 : ℝ) * (135 / 100 : ℝ) ^ 3) ^ 394) *
      (∑ n ∈ Finset.range x, ((Nat.choose n 2 : ℕ) : ℝ) * Real.sqrt (4 / 5) ^ (n + 1)) ≤ (1 / 4 : ℝ) * (1 / (2 : ℝ) ^ e) :=
    (mul_le_mul_of_nonneg_left ((geom_deg3_le (Real.sqrt_nonneg _) hr45_lt x).trans
      (pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr hr45_lt).le) hhs45 3)) (by positivity)).trans
      (hbound_sq (by norm_num) (by norm_num) (by positivity) (by norm_num) (by norm_num) hcast_r3)
  have ht4 : 2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - b) * (235 / 100 : ℝ) ^ 394) *
      (∑ n ∈ Finset.range x, (n : ℝ) * Real.sqrt (qrt (1 / 2)) ^ (n + 1)) ≤ 3 * (1 / (2 : ℝ) ^ e) := by
    have hhs144 : (∑ n ∈ Finset.range x, (n : ℝ) * Real.sqrt (qrt (1 / 2)) ^ (n + 1)) ≤ 144 := by
      refine (geom_deg2_le (Real.sqrt_nonneg _) hr8_lt x).trans ?_
      have := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr hr8_lt).le) hhs8 2
      norm_num at this; exact this
    refine (mul_le_mul_of_nonneg_left hhs144 (by positivity)).trans ?_
    -- Raise both sides to the 8th power (`2^(8*e)` cancels identically!)
    have h8 : (2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - b) * (235 / 100 : ℝ) ^ 394) * 144) ^ 8 ≤
        (3 * (1 / (2 : ℝ) ^ e)) ^ 8 := by
      have hsq : (Real.sqrt ((qrt (1 / 2)) ^ (5516 - b) * (235 / 100 : ℝ) ^ 394)) ^ 8 =
          (1 / 2 : ℝ) ^ (5516 - b) * (235 / 100 : ℝ) ^ 1576 := by
        rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul,
            Real.sq_sqrt (mul_nonneg (pow_nonneg (qrt_nonneg _) _) (by positivity)),
            mul_pow, ← pow_mul, mul_comm (5516 - b) 4, pow_mul, qrt_pow_four (by norm_num),
            ← pow_mul]
      rw [mul_pow, mul_pow, hsq, mul_pow]
      have hpow_rhs : (1 / (2 : ℝ) ^ e) ^ 8 = ((2 : ℝ) ^ (8 * e))⁻¹ := by
        rw [one_div_pow, ← pow_mul, mul_comm e 8, one_div]
      rw [hpow_rhs]
      have hpow_half : (1 / 2 : ℝ) ^ (5516 - b) ≤ (1 / 2 : ℝ) ^ (2148 + 8 * e) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hrat : (2 : ℝ) ^ 160 * 144 ^ 8 * (235 / 100 : ℝ) ^ 1576 ≤ 3 ^ 8 * (2 : ℝ) ^ 2148 := by
        have h := (Rat.cast_le (K := ℝ)).mpr cert_lf_case4_rat
        simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h
      calc ((2 : ℝ) ^ 20) ^ 8 * ((1 / 2 : ℝ) ^ (5516 - b) * (235 / 100 : ℝ) ^ 1576) * 144 ^ 8
          ≤ ((2 : ℝ) ^ 20) ^ 8 * ((1 / 2 : ℝ) ^ (2148 + 8 * e) * (235 / 100 : ℝ) ^ 1576) * 144 ^ 8 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_half (by positivity)) (by positivity)) (by positivity)
        _ = ((2 : ℝ) ^ 160 * 144 ^ 8 * (235 / 100 : ℝ) ^ 1576) / ((2 : ℝ) ^ 2148 * (2 : ℝ) ^ (8 * e)) := by
            rw [pow_add, one_div_pow, one_div_pow]; ring
        _ ≤ (3 ^ 8 * (2 : ℝ) ^ 2148) / ((2 : ℝ) ^ 2148 * (2 : ℝ) ^ (8 * e)) :=
            div_le_div_of_nonneg_right hrat (by positivity)
        _ = 3 ^ 8 * ((2 : ℝ) ^ (8 * e))⁻¹ := by
            have hne : (2 : ℝ) ^ 2148 ≠ 0 := by positivity
            field_simp
    by_contra hlt; push Not at hlt
    have : (3 * (1 / (2 : ℝ) ^ e)) ^ 8 < (2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - b) * (235 / 100 : ℝ) ^ 394) * 144) ^ 8 :=
      pow_lt_pow_left₀ hlt (by positivity) (by decide)
    linarith
  unfold lfPotential
  linarith

end Circuit.FringeWide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

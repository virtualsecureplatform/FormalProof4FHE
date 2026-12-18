module

public import FormalProof4FHE.TFHE.PBSUniform
public import FormalProof4FHE.TFHE.PBSStock

@[expose] public section

/-! The stock subset switch leaves the rounded shared prefix additive.
The discarded five-bit fields are jointly uniform even with all suffix
masks and the switching table fixed. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open Words Projected
open scoped BigOperators Fin.CommRing

noncomputable section

abbrev RoundIdx := Fin stock.n
abbrev Prefix := RoundIdx → Word

def withPrefix (s : Setup stock) (a : Prefix) : Setup stock :=
  { s with prefixMask := fun i => (a i).val }

/-- Translate an arbitrary subset of the fresh mask by multiples of one
low torus unit. This is a permutation even across 32-bit wraparound. -/
def movePrefix (b : RoundIdx → Fin 32) : Equiv.Perm Prefix :=
  Equiv.piCongrRight fun i => addWord (65536 * (b i).val)

/-- A translation before narrowing can be certified modulo the high
torus. This also applies to a weighted sum of several input masks. -/
theorem shift_mask (s : Setup stock) (a a' : RoundIdx → ℤ) (b : RoundIdx → Fin 32)
    (i : RoundIdx) (h : a' i ≡ a i + 65536 * (b i).val [ZMOD 2^32]) :
    (({s with prefixMask := a'}).address 0 0).mask i ≡
      (({s with prefixMask := a}).address 0 0).mask i + (b i).val [ZMOD 32] := by
  suffices ∀ k, ({s with prefixMask := a'}).switchedState 0 0 k (some i) ≡
      ({s with prefixMask := a}).switchedState 0 0 k (some i) + (b i).val [ZMOD 32] from
    this (switched stock)
  intro k
  induction k with
  | zero =>
    have hc : i.val < copied stock := i.isLt
    simp only [Setup.switchedState, states, lowInput, dite_eq_left hc, Setup.input]
    change nearest (a' i) 16 ≡
      nearest (a i) 16 + (b i).val [ZMOD 32]
    norm_num [nearest, halfStep, Int.ModEq] at h ⊢
    omega
  | succ k ih =>
    unfold Setup.switchedState at *
    rw [states, states]
    split
    · simp only [switchUpdate, Setup.rows] at ih ⊢
      change _ % 65536 ≡ _ % 65536 + _ [ZMOD 32]
      unfold Int.ModEq at *
      omega
    · exact ih

theorem moved_mask (s : Setup stock) (a : Prefix) (b : RoundIdx → Fin 32) (i : RoundIdx) :
    ((withPrefix s (movePrefix b a)).address 0 0).mask i ≡
      ((withPrefix s a).address 0 0).mask i + (b i).val [ZMOD 32] :=
  shift_mask s (fun i => (a i).val) (fun i => (movePrefix b a i).val) b i
    (addWord_mod _ _)

def lowField (s : Setup stock) (i : RoundIdx) : Fin 32 :=
  ((s.address 0 0).mask i : Fin 32)

theorem moved_fields (s : Setup stock) (a : Prefix) (b : RoundIdx → Fin 32) :
    lowField (withPrefix s (movePrefix b a)) = lowField (withPrefix s a) + b := by
  funext i
  have h := moved_mask s a b i
  rw [lowField, Pi.add_apply, lowField]
  apply Fin.ext
  rw [Fin.val_intCast, Fin.val_add, Fin.val_intCast]
  norm_num [Int.ModEq] at h
  omega

/-- Equality on every real-valued test, including tests of the full vector. -/
theorem fields_uniform {α : Type*} [Fintype α] [Nonempty α] (u : α → Setup stock)
    (e : (RoundIdx → Fin 32) → Equiv.Perm α)
    (h : ∀ a b, lowField (u (e b a)) = lowField (u a) + b)
    (f : (RoundIdx → Fin 32) → ℝ) :
    (𝔼 a, f (lowField (u a))) = 𝔼 b, f b := by
  have he (b : RoundIdx → Fin 32) :
      (𝔼 a, f (lowField (u a) + b)) = 𝔼 a, f (lowField (u a)) :=
    Fintype.expect_equiv (e b) _ _ (fun a => by rw [h a b])
  have ht (a : α) :
      (𝔼 b, f (lowField (u a) + b)) = 𝔼 b, f b :=
    Fintype.expect_equiv (Equiv.addLeft (lowField (u a))) _ _ (fun _ => rfl)
  have hc := Finset.expect_comm Finset.univ Finset.univ
    (fun (b : RoundIdx → Fin 32) a => f (lowField (u a) + b))
  simpa only [he, ht, Fintype.expect_const] using hc

theorem prefix_uniform (s : Setup stock) (f : (RoundIdx → Fin 32) → ℝ) :
    (𝔼 a, f (lowField (withPrefix s a))) = 𝔼 b, f b :=
  fields_uniform (withPrefix s) movePrefix (moved_fields s) f

def lowAbs (j : Fin 32) := (roundingError j.val 5).natAbs

theorem sum_lowAbs : (∑ j, lowAbs j) = 32 * 8 := by
  rw [← List.sum_ofFn]
  decide +kernel

theorem lowAbs_eq (s : Setup stock) (i : RoundIdx) :
    lowAbs (lowField s i) = ((s.address 0 0).res i).natAbs := by
  unfold lowAbs lowField AddressData.res
  apply congrArg Int.natAbs
  rw [show stock.lowBits - 11 = 5 by decide +kernel]
  generalize (s.address 0 0).mask i = x
  norm_num [Fin.val_intCast, roundingError, halfStep]
  omega

def lowScore (j : Fin 32) : ℝ := ((lowAbs j:ℝ) - 8) / 64

theorem low_mgf : (𝔼 j, Real.exp (lowScore j)) ≤ Real.exp (1/64) := by
  have h (j : Fin 32) : |lowScore j| ≤ 1/8 := by
    have hh : (lowAbs j : ℝ) ≤ 16 := by
      exact_mod_cast (show lowAbs j ≤ 16 by norm_num [lowAbs,roundingError,halfStep]; omega)
    unfold lowScore
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (lowAbs j)]
  have h' (j : Fin 32) : Real.exp (lowScore j) ≤ 1 + lowScore j + 1/64 := by
    have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ((h j).trans (by norm_num)))).2
    nlinarith [sq_abs (lowScore j), abs_nonneg (lowScore j), h j]
  refine (Finset.expect_le_expect (fun j _ => h' j)).trans ?_
  have h0 : (𝔼 j, lowScore j) = 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    unfold lowScore
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Nat.cast_sum, sum_lowAbs,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, h0, Fintype.expect_const,
    Fintype.expect_const, add_zero, add_comm]
  exact Real.add_one_le_exp _

theorem prefix_tail_of_uniform {α : Type*} [Fintype α] [Nonempty α] (u : α → Setup stock)
    (law : ∀ f : (RoundIdx → Fin 32) → ℝ, (𝔼 a, f (lowField (u a))) = 𝔼 b, f b) :
    (𝔼 a, flag (maskPass (u a) ≠ true)) ≤ 1 / 2^43 := by
  let f (v : RoundIdx → Fin 32) := Real.exp (∑ i, lowScore (v i))
  have hm : (𝔼 a, f (lowField (u a))) ≤ Real.exp (630 * (1/64)) := by
    rw [law]
    have hc : Fintype.card RoundIdx = 630 := Fintype.card_fin _
    simpa only [hc, Nat.cast_ofNat, f]
      using exp_product (ι := RoundIdx) (fun _ j => lowScore j) (fun _ => low_mgf)
  refine exp_tail (fun a => ∑ i, lowScore (lowField (u a) i))
    (b := 3152/64) hm ?_ ?_
  · intro a h
    let t := u a
    change maskPass t ≠ true at h
    simp only [maskPass, maskOK, List.length_ofFn, beq_self_eq_true, Bool.true_and,
      ne_eq, decide_eq_true_eq, List.map_ofFn, List.sum_ofFn, Function.comp_apply] at h
    have hh : 2^16 < 8 * ∑ i, ((t.address 0 0).res i).natAbs := lt_of_not_ge h
    have hc := (Nat.cast_lt (α := ℝ)).mpr hh
    push_cast at hc
    change 3152/64 ≤ ∑ i, lowScore (lowField t i)
    simp only [lowScore, lowAbs_eq, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : (stock.n : ℝ) = 630 := by norm_num [stock, tfhepp]
    rw [hn]
    linarith
  · push_cast
    linarith [Real.log_two_lt_d9]

theorem prefix_tail (s : Setup stock) :
    (𝔼 a, flag (maskPass (withPrefix s a) ≠ true)) ≤ 1 / 2^41 :=
  (prefix_tail_of_uniform (withPrefix s) (prefix_uniform s)).trans (by norm_num)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

module
public import FormalProof4FHE.TFHE.PBSFringeWideLFCore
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
# Legendre-Fenchel probability bounds for Cases 1 & 2 (`r = 0 + loop` and `r = 1, no loop`)

Also provides shared modular arithmetic, `space_cover_le_targets`, and `wordTag` Walsh tools
used by `PBSFringeWideBranchLF2.lean` for Cases 3, 4, and `r = 3`.
-/

/-! ## Section 1: Product multiset-cover bridge and modular word arithmetic -/

private theorem single_le_sum_univ {α : Type*} [Fintype α] (g : α → ℝ)
    (hg : ∀ a, 0 ≤ g a) (a0 : α) : g a0 ≤ ∑ a : α, g a :=
  Finset.single_le_sum (fun a _ => hg a) (Finset.mem_univ a0)

theorem expect_prod_pi {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] (f : α → β → ℝ) :
    (𝔼 y : α → β, ∏ i : α, f i (y i)) = ∏ i : α, 𝔼 x : β, f i x := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  have hps : (∑ y : α → β, ∏ i : α, f i (y i)) = ∏ i : α, ∑ x : β, f i x :=
    (Fintype.prod_sum f).symm
  rw [hps]
  push_cast; rfl

/-- General product multiset-cover bound into `Grouped.targets w f`. -/
theorem space_cover_le_targets (w : Finset Op) (f : ℕ → Space)
    (cover : Suffix → Word → (Fin 7 × Bool → ZMod 2) → Prop)
    (cnt : Suffix → Word → (Fin 7 × Bool → ZMod 2) → ℝ)
    (hcnt0 : ∀ i x z, 0 ≤ cnt i x z)
    (hcov : ∀ i x z, flag (cover i x z) ≤ cnt i x z) :
    (𝔼 y : Space, flag (∃ m ∈ Grouped.targets w f, ∀ i : Suffix, cover i (y i) (flatMarks m i))) ≤
      ∑ m : Marks,
        (∏ i : Suffix, (𝔼 x : Word, cnt i x (flatMarks m i))) * flag (m ∈ Grouped.targets w f) := by
  have hpt : ∀ y : Space,
      flag (∃ m ∈ Grouped.targets w f, ∀ i : Suffix, cover i (y i) (flatMarks m i)) ≤
        ∑ m : Marks, (∏ i : Suffix, cnt i (y i) (flatMarks m i)) * flag (m ∈ Grouped.targets w f) := by
    intro y
    have hnn : ∀ m : Marks,
        0 ≤ (∏ i : Suffix, cnt i (y i) (flatMarks m i)) * flag (m ∈ Grouped.targets w f) :=
      fun m => mul_nonneg (Finset.prod_nonneg fun i _ => hcnt0 i (y i) _) (flag_nonneg _)
    by_cases h : ∃ m ∈ Grouped.targets w f, ∀ i : Suffix, cover i (y i) (flatMarks m i)
    · rw [flag_true h]
      rcases h with ⟨m0, hm0, hmc⟩
      have h1prod : ∀ (s : Finset Suffix) (g : Suffix → ℝ), (∀ i ∈ s, 1 ≤ g i) → 1 ≤ ∏ i ∈ s, g i := by
        intro s g hg
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t hat ih =>
          rw [Finset.prod_insert hat]
          exact one_le_mul_of_one_le_of_one_le (hg a (Finset.mem_insert_self ..))
            (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
      have hterm : 1 ≤ (∏ i : Suffix, cnt i (y i) (flatMarks m0 i)) * flag (m0 ∈ Grouped.targets w f) := by
        rw [flag_true hm0, mul_one]
        exact h1prod Finset.univ _ fun i _ => by rw [← flag_true (hmc i)]; exact hcov i (y i) _
      exact hterm.trans (single_le_sum_univ _ hnn m0)
    · rw [flag_false h]
      exact Finset.sum_nonneg fun m _ => hnn m
  refine (Finset.expect_le_expect fun y _ => hpt y).trans ?_
  have hcomm :
      (𝔼 y : Space, ∑ m : Marks, (∏ i : Suffix, cnt i (y i) (flatMarks m i)) * flag (m ∈ Grouped.targets w f)) =
      ∑ m : Marks, 𝔼 y : Space, (∏ i : Suffix, cnt i (y i) (flatMarks m i)) * flag (m ∈ Grouped.targets w f) := by
    simp only [Fintype.expect_eq_sum_div_card]
    rw [Finset.sum_comm, Finset.sum_div]
  rw [hcomm]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [← Finset.expect_mul]
  refine mul_le_mul_of_nonneg_right ?_ (flag_nonneg _)
  exact (expect_prod_pi (fun i x => cnt i x (flatMarks m i))).le

/-- Congruence invariance of `qWord` and `rWord` modulo `2^32`. -/
theorem qWord_congr {x y : ℤ} (h : x ≡ y [ZMOD 2 ^ 32]) : qWord x = qWord y := by
  unfold qWord
  have hm : (x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
      (y + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) := by
    unfold Int.ModEq at h
    omega
  simp only [hm]

theorem rWord_congr {x y : ℤ} (h : x ≡ y [ZMOD 2 ^ 32]) : rWord x = rWord y := by
  unfold rWord
  have hm : (x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
      (y + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) := by
    unfold Int.ModEq at h
    omega
  simp only [hm]

theorem tag_congr {x y : ℤ} (h : x ≡ y [ZMOD 2 ^ 32]) : Rectangle.tag x = Rectangle.tag y := by
  rw [tag_eq_wordTag, tag_eq_wordTag, qWord_congr h]

/-- Adding a small nonnegative offset `δ < 262144` either keeps `qWord` or increments it by `1 mod 16384`. -/
theorem qWord_add_small (x : ℤ) {δ : ℕ} (hδ : δ < 262144) :
    (qWord (x + δ) = qWord x) ∨
    (262144 - δ ≤ (rWord x).val ∧ qWord (x + δ) = qWord x + 1) := by
  have hdx := word_decomp x
  have hmod : (x + δ + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
      (262144 * ((qWord x).val : ℤ) + ((rWord x).val : ℤ) + (δ : ℤ)) % (2 ^ 32 : ℤ) := by
    have h1 : x + δ + 262144 * 10922 + 131072 = (x + 262144 * 10922 + 131072) + δ := by ring
    rw [h1, Int.add_emod, hdx, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ δ) (by omega : (δ : ℤ) < 2 ^ 32)]
  set q := (qWord x).val
  set r := (rWord x).val
  have hq : q < 16384 := (qWord x).isLt
  have hr : r < 262144 := (rWord x).isLt
  by_cases hlt : r + δ < 262144
  · left
    apply Fin.ext
    unfold qWord
    dsimp only
    rw [hmod]
    have hsum : 0 ≤ 262144 * (q : ℤ) + r + δ ∧ 262144 * (q : ℤ) + r + δ < 2 ^ 32 := by omega
    rw [Int.emod_eq_of_lt hsum.1 hsum.2]
    omega
  · right
    refine ⟨by omega, ?_⟩
    apply Fin.ext
    unfold qWord
    simp only [Fin.val_add, Fin.val_one]
    rw [hmod]
    by_cases hqtop : q + 1 < 16384
    · have hsum : 0 ≤ 262144 * (q : ℤ) + r + δ ∧ 262144 * (q : ℤ) + r + δ < 2 ^ 32 := by omega
      rw [Int.emod_eq_of_lt hsum.1 hsum.2]
      omega
    · have hqeq : q = 16383 := by omega
      have hwrap : (262144 * (q : ℤ) + r + δ) % (2 ^ 32 : ℤ) = (r + δ - 262144 : ℤ) := by
        have : 262144 * (q : ℤ) + r + δ = (r + δ - 262144 : ℤ) + 2 ^ 32 := by omega
        rw [this, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hwrap]
      omega

/-- Shifting `x` by `widen d`: `pair x y i ≡ pair (x + widen d) y i + (d i).val [ZMOD 2^32]`. -/
theorem pair_sub_widen (x y : Space) (d : Offset) (i : Suffix) :
    Rectangle.pair x y i ≡ Rectangle.pair (x + widen d) y i + (d i).val [ZMOD 2 ^ 32] := by
  unfold Rectangle.pair widen
  simp only [Pi.add_apply, Fin.val_add]
  have h1 : (((x i).val + (d i).val) % 2 ^ 32 : ℤ) ≡ (x i).val + (d i).val [ZMOD 2 ^ 32] :=
    Int.mod_modEq _ _
  unfold Int.ModEq at h1 ⊢
  omega

theorem pair_loop_sub_widen (x : Space) (d : Offset) (i : Suffix) :
    Rectangle.pair x x i ≡ Rectangle.pair (x + widen d) (x + widen d) i + 2 * (d i).val [ZMOD 2 ^ 32] := by
  unfold Rectangle.pair widen
  simp only [Pi.add_apply, Fin.val_add]
  have h1 : (((x i).val + (d i).val) % 2 ^ 32 : ℤ) ≡ (x i).val + (d i).val [ZMOD 2 ^ 32] :=
    Int.mod_modEq _ _
  unfold Int.ModEq at h1 ⊢
  omega

/-- Bijection `Word ≃ Bool × (Fin 16384 × Fin 131072)` aligned with `qWord (-2*x)` and `rWord (-2*x) / 2`. -/
private def evenOfWord (x : Word) : Bool × (Fin 16384 × Fin 131072) :=
  let u := -(x.val : ℤ) - (x.val : ℤ)
  (decide (2 ^ 31 ≤ x.val),
   (qWord u,
    ⟨(rWord u).val / 2, by have := (rWord u).isLt; omega⟩))

private theorem evenOfWord_bijective : Function.Bijective evenOfWord := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro x₁ x₂ h
    have hb : decide (2 ^ 31 ≤ x₁.val) = decide (2 ^ 31 ≤ x₂.val) := congrArg Prod.fst h
    have hq : ((qWord (-(x₁.val : ℤ) - (x₁.val : ℤ))).val : ℤ) =
        ((qWord (-(x₂.val : ℤ) - (x₂.val : ℤ))).val : ℤ) :=
      congrArg (fun p => (p.2.1.val : ℤ)) h
    have hr2 : (rWord (-(x₁.val : ℤ) - (x₁.val : ℤ))).val / 2 =
        (rWord (-(x₂.val : ℤ) - (x₂.val : ℤ))).val / 2 :=
      congrArg (fun p => p.2.2.val) h
    have hev1 : (rWord (-(x₁.val : ℤ) - (x₁.val : ℤ))).val % 2 = 0 := by
      have hd := word_decomp (-(x₁.val : ℤ) - (x₁.val : ℤ))
      have hm2 : (-(x₁.val : ℤ) - (x₁.val : ℤ) + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) % 2 = 0 := by
        rw [Int.emod_emod_of_dvd _ (by decide : (2 : ℤ) ∣ 2 ^ 32)]; omega
      omega
    have hev2 : (rWord (-(x₂.val : ℤ) - (x₂.val : ℤ))).val % 2 = 0 := by
      have hd := word_decomp (-(x₂.val : ℤ) - (x₂.val : ℤ))
      have hm2 : (-(x₂.val : ℤ) - (x₂.val : ℤ) + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) % 2 = 0 := by
        rw [Int.emod_emod_of_dvd _ (by decide : (2 : ℤ) ∣ 2 ^ 32)]; omega
      omega
    have hr : ((rWord (-(x₁.val : ℤ) - (x₁.val : ℤ))).val : ℤ) =
        ((rWord (-(x₂.val : ℤ) - (x₂.val : ℤ))).val : ℤ) := by omega
    have hd1 := word_decomp (-(x₁.val : ℤ) - (x₁.val : ℤ))
    have hd2 := word_decomp (-(x₂.val : ℤ) - (x₂.val : ℤ))
    have heq : (-(x₁.val : ℤ) - (x₁.val : ℤ) + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
        (-(x₂.val : ℤ) - (x₂.val : ℤ) + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) := by
      rw [hd1, hd2, hq, hr]
    have hdiff : (2 * ((x₂.val : ℤ) - (x₁.val : ℤ))) % (2 ^ 32 : ℤ) = 0 := by
      have := congrArg (fun z => (z - (-(x₂.val : ℤ) - (x₂.val : ℤ) + 262144 * 10922 + 131072)) % (2 ^ 32 : ℤ)) heq
      simp only [Int.emod_sub_emod] at this
      have hL : (-(x₁.val : ℤ) - (x₁.val : ℤ) + 262144 * 10922 + 131072 -
          (-(x₂.val : ℤ) - (x₂.val : ℤ) + 262144 * 10922 + 131072)) = 2 * ((x₂.val : ℤ) - (x₁.val : ℤ)) := by ring
      rw [hL, sub_self, Int.zero_emod] at this
      exact this
    have hx1 : (x₁.val : ℤ) < 2 ^ 32 := by exact_mod_cast x₁.isLt
    have hx2 : (x₂.val : ℤ) < 2 ^ 32 := by exact_mod_cast x₂.isLt
    apply Fin.ext
    by_cases h1 : 2 ^ 31 ≤ x₁.val
    · by_cases h2 : 2 ^ 31 ≤ x₂.val
      · omega
      · simp only [h1, h2, decide_true, decide_false] at hb; exact absurd hb (by decide)
    · by_cases h2 : 2 ^ 31 ≤ x₂.val
      · simp only [h1, h2, decide_true, decide_false] at hb; exact absurd hb (by decide)
      · omega
  · change Fintype.card (Fin (2 ^ 32)) = Fintype.card (Bool × (Fin 16384 × Fin 131072))
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    norm_num

private def evenEquiv : Word ≃ Bool × (Fin 16384 × Fin 131072) :=
  Equiv.ofBijective evenOfWord evenOfWord_bijective

/-- Bijection for `wordTag` Walsh sum factorization over `Fin 7` digits. -/
theorem walsh_uniform_wordTag (ξ : Fin 7 × Bool → ZMod 2) :
    (𝔼 q : Fin 16384, chi ξ (fun p => wordTag q p.1 p.2)) =
      ∏ r : Fin 7, (hat1Int (pack2 (fun b => ξ (r, b))) : ℝ) / 4 := by
  let digEquiv : Fin 16384 ≃ (Fin 7 → Fin 4) :=
    { toFun := fun q r => ⟨(q.val / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩
      invFun := fun d => ⟨∑ r : Fin 7, (d r).val * 4 ^ r.val, by
        have h : ∀ r : Fin 7, (d r).val ≤ 3 := fun r => by have := (d r).isLt; omega
        simp only [Fin.sum_univ_seven]
        have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
        have h4 := h 4; have h5 := h 5; have h6 := h 6
        norm_num at *; omega⟩
      left_inv := fun q => by
        apply Fin.ext
        simp only [Fin.sum_univ_seven]
        have hq := q.isLt; norm_num at *; omega
      right_inv := fun d => by
        funext r
        apply Fin.ext
        simp only [Fin.sum_univ_seven]
        have h0 := (d 0).isLt; have h1 := (d 1).isLt; have h2 := (d 2).isLt; have h3 := (d 3).isLt
        have h4 := (d 4).isLt; have h5 := (d 5).isLt; have h6 := (d 6).isLt
        fin_cases r <;> norm_num <;> omega }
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
  have hchi : ∀ (d : Fin 7 → Fin 4),
      chi ξ (fun p => digTag (d p.1) p.2) = ∏ r : Fin 7, chi (fun b => ξ (r, b)) (digTag (d r)) := by
    intro d
    have hdot : dot ξ (fun p => digTag (d p.1) p.2) = ∑ r : Fin 7, dot (fun b => ξ (r, b)) (digTag (d r)) := by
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
  have hrew : (𝔼 q : Fin 16384, chi ξ (fun p => wordTag q p.1 p.2)) =
      𝔼 d : Fin 7 → Fin 4, ∏ r : Fin 7, chi (fun b => ξ (r, b)) (digTag (d r)) := by
    rw [Fintype.expect_equiv digEquiv _ _ (fun q => ?_)]
    rw [← hchi]; rfl
  rw [hrew]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hps : (∑ d : Fin 7 → Fin 4, ∏ r : Fin 7, chi (fun b => ξ (r, b)) (digTag (d r))) =
      ∏ r : Fin 7, ∑ u : Fin 4, chi (fun b => ξ (r, b)) (digTag u) :=
    (Fintype.prod_sum (fun (r : Fin 7) (u : Fin 4) => chi (fun b => ξ (r, b)) (digTag u))).symm
  rw [hps, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  congr 1
  · exact Finset.prod_congr rfl fun r _ => hat1_eq (fun b => ξ (r, b))
  · norm_num

/-- Helper: `lfFactor (3/4)` of the single-digit Walsh magnitude `|hat1Int (pack2 ξ)| / 4` is `≤ 1`. -/
theorem lfFactor_hat1_le_one :
    lfFactor (3 / 4 : ℝ) (fun ξ : Bool → ZMod 2 => |(hat1Int (pack2 ξ) : ℝ) / 4|) ≤ 1 := by
  let e : (Fin 2 → ZMod 2) ≃ (Bool → ZMod 2) :=
    { toFun := fun v b => if b then v 1 else v 0
      invFun := fun ξ i => if i = 0 then ξ false else ξ true
      left_inv := fun v => by funext i; fin_cases i <;> rfl
      right_inv := fun ξ => by funext b; cases b <;> rfl }
  have hpack : ∀ n : Fin 4, pack2 (e (bitsEquiv 2 n)) = n := fun n => by
    fin_cases n <;> decide
  have hlf_eq : lfFactor (3 / 4 : ℝ) (fun ξ : Bool → ZMod 2 => |(hat1Int (pack2 ξ) : ℝ) / 4|) =
      lfFactor (3 / 4 : ℝ) (fun v : Fin 2 → ZMod 2 => |(hat1Int (pack2 (e v)) : ℝ) / 4|) := by
    open scoped Classical in
    unfold lfFactor
    have hcard : Fintype.card Bool = Fintype.card (Fin 2) := by decide
    have htop_nn : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (g : (γ → ZMod 2) → ℝ),
        (∀ x, 0 ≤ g x) → ∀ k, 0 ≤ topAvg g k := by
      intro γ _ _ g hg k
      unfold topAvg
      split_ifs with hne
      · exact div_nonneg (le_trans (Finset.sum_nonneg fun _ _ => hg _)
          (Finset.le_sup' (f := fun S : Finset (γ → ZMod 2) => ∑ x ∈ S, g x) hne.choose_spec)) (by positivity)
      · exact le_rfl
    have htop : ∀ k, topAvg (fun ξ : Bool → ZMod 2 => |(hat1Int (pack2 ξ) : ℝ) / 4|) k =
        topAvg (fun v : Fin 2 → ZMod 2 => |(hat1Int (pack2 (e v)) : ℝ) / 4|) k := by
      intro k
      apply le_antisymm
      · refine topAvg_le _ k (htop_nn _ (fun _ => abs_nonneg _) k) fun S hS => ?_
        let S' := S.image e.symm
        have hS' : S'.card = 2 ^ k := by
          rw [Finset.card_image_of_injective _ e.symm.injective, hS]
        have hsum : ∑ x ∈ S, |(hat1Int (pack2 x) : ℝ) / 4| =
            ∑ v ∈ S', |(hat1Int (pack2 (e v)) : ℝ) / 4| := by
          rw [Finset.sum_image (fun _ _ _ _ h => e.symm.injective h)]
          exact Finset.sum_congr rfl fun x _ => by simp
        rw [hsum]
        exact sum_le_topAvg _ S' hS'
      · refine topAvg_le _ k (htop_nn _ (fun _ => abs_nonneg _) k) fun S' hS' => ?_
        let S := S'.image e
        have hS : S.card = 2 ^ k := by
          rw [Finset.card_image_of_injective _ e.injective, hS']
        have hsum : ∑ v ∈ S', |(hat1Int (pack2 (e v)) : ℝ) / 4| =
            ∑ x ∈ S, |(hat1Int (pack2 x) : ℝ) / 4| :=
          (Finset.sum_image (s := S') (f := fun x => |(hat1Int (pack2 x) : ℝ) / 4|)
            (fun _ _ _ _ h => e.injective h)).symm
        rw [hsum]
        exact sum_le_topAvg _ S hS
    simp_rw [hcard, htop]
  rw [hlf_eq]
  have hcert := lfFactor_le_lfCertNat (d := 2) (denom := 4) (bnum := 3) (bden := 4) (scale := 100)
    (fun v : Fin 2 → ZMod 2 => |(hat1Int (pack2 (e v)) : ℝ) / 4|)
    (fun n : Fin 4 => (hat1Int n).natAbs) taus2 (by decide) (by decide) (by decide) (by decide)
    (fun n => by
      rw [hpack n, abs_div, show |(4 : ℝ)| = 4 by norm_num, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact le_rfl)
  refine hcert.trans ?_
  have h100 : (lfCertNat 2 (fun xi => (hat1Int xi).natAbs) taus2 4 3 4 100 : ℝ) ≤ 100 := by
    exact_mod_cast cert_case12
  rw [div_le_one (by norm_num)]
  exact h100

/-- Linear equivalence flattening `Suffix → (Fin 7 × Bool → ZMod 2)` to `Suffix × Fin 7 → (Bool → ZMod 2)`. -/
private def flatFin7Equiv :
    (Suffix → (Fin 7 × Bool → ZMod 2)) ≃ₗ[ZMod 2] (Suffix × Fin 7 → (Bool → ZMod 2)) where
  toFun ξ p b := ξ p.1 (p.2, b)
  invFun η i rb := η (i, rb.1) rb.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Shared subspace-to-digit bound for `Cases 1 & 2` at `B = 3/4`. -/
private theorem subspace_hat1_bound
    (W : Submodule (ZMod 2) (Suffix → (Fin 7 × Bool → ZMod 2)))
    {k : ℕ} (hdimW : k ≤ Module.finrank (ZMod 2) W) :
    (1 / (2 ^ Module.finrank (ZMod 2) W : ℝ)) *
      ∑ ξ ∈ subFinset W, ∏ i : Suffix, ∏ r : Fin 7, |(hat1Int (pack2 (fun b => ξ i (r, b))) : ℝ) / 4| ≤
      (3 / 4 : ℝ) ^ k := by
  let W' : Submodule (ZMod 2) (Suffix × Fin 7 → (Bool → ZMod 2)) := W.map flatFin7Equiv.toLinearMap
  have hdimW' : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) W' :=
    (flatFin7Equiv.submoduleMap W).finrank_eq
  have hprod_eq (ξ : Suffix → (Fin 7 × Bool → ZMod 2)) :
      (∏ i : Suffix, ∏ r : Fin 7, |(hat1Int (pack2 (fun b => ξ i (r, b))) : ℝ) / 4|) =
      ∏ p : Suffix × Fin 7, |(hat1Int (pack2 (flatFin7Equiv ξ p)) : ℝ) / 4| :=
    (Fintype.prod_prod_type (fun p : Suffix × Fin 7 => |(hat1Int (pack2 (flatFin7Equiv ξ p)) : ℝ) / 4|)).symm
  have himg : subFinset W' = (subFinset W).image flatFin7Equiv := by
    ext η
    simp only [W', mem_subFinset, Finset.mem_image, Submodule.mem_map, LinearEquiv.coe_coe]
  have hsumW' :
      (∑ ξ ∈ subFinset W, ∏ i : Suffix, ∏ r : Fin 7, |(hat1Int (pack2 (fun b => ξ i (r, b))) : ℝ) / 4|) =
      ∑ η ∈ subFinset W', ∏ p : Suffix × Fin 7, |(hat1Int (pack2 (η p)) : ℝ) / 4| := by
    rw [himg, Finset.sum_image (fun _ _ _ _ h => flatFin7Equiv.injective h)]
    exact Finset.sum_congr rfl fun ξ _ => hprod_eq ξ
  rw [hdimW', hsumW']
  have hsb := subspace_block_bound W'
    (fun _ ξ => |(hat1Int (pack2 ξ) : ℝ) / 4|) (fun _ _ => abs_nonneg _) (by norm_num : (0 : ℝ) < 3 / 4)
  refine hsb.trans ?_
  have hlf1 : ∏ _p : Suffix × Fin 7, lfFactor (3 / 4 : ℝ) (fun ξ => |(hat1Int (pack2 ξ) : ℝ) / 4|) ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (lfFactor_nonneg (by norm_num) _ (fun _ => abs_nonneg _)) lfFactor_hat1_le_one
  have hpow : (3 / 4 : ℝ) ^ Module.finrank (ZMod 2) W' ≤ (3 / 4 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hdimW' ▸ hdimW)
  calc (3 / 4 : ℝ) ^ Module.finrank (ZMod 2) W' *
        ∏ _p : Suffix × Fin 7, lfFactor (3 / 4 : ℝ) (fun ξ => |(hat1Int (pack2 ξ) : ℝ) / 4|)
      ≤ (3 / 4 : ℝ) ^ k * 1 :=
        mul_le_mul hpow hlf1 (Finset.prod_nonneg fun _ _ => lfFactor_nonneg (by norm_num) _ (fun _ => abs_nonneg _)) (by positivity)
    _ = (3 / 4 : ℝ) ^ k := mul_one _

/-! ## Section 2: Cases 1 & 2 (`r = 0 + loop` and `r = 1, no loop`) -/

/-- Case 2 (`r = 1`, no loop): `s = {(a, b)}` with `b < a`. -/
theorem branch_r1 {ρ : Type} [Fintype ρ] [Nonempty ρ]
    (v : Exposure.Trace ρ) (a b : ℕ) (w : Finset Op) (hba : b < a)
    (hw : orderedEdges w) (he : ∀ p ∈ w, p.1 < a) (ha : Seam.ready v a) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧
      edgesum {(a, b)} (v.get R z) ∈ Grouped.targets w (v.get R z))) ≤
      2 ^ 10 * Real.sqrt ((3 / 4 : ℝ) ^ (5516 - w.card) * (1111 / 1024 : ℝ) ^ 394) := by
  let P : RingTape → ρ → Space → Prop :=
    fun R z x => label x (v.get R z b) ∈ Grouped.targets w (v.get R z)
  let Q : RingTape → ρ → Space → Prop :=
    fun R z y => ∃ m ∈ Grouped.targets w (v.get R z), ∀ i : Suffix,
      let u := Rectangle.pair y (v.get R z b) i
      (flatMarks m i = fun p => wordTag (qWord u) p.1 p.2) ∨
      (262144 - 22272 ≤ (rWord u).val ∧ flatMarks m i = fun p => wordTag (qWord u + 1) p.1 p.2)
  have hrew : ∀ R z, flag (v.ok R z a ∧ edgesum {(a, b)} (v.get R z) ∈ Grouped.targets w (v.get R z)) =
      flag (v.ok R z a ∧ P R z (v.get R z a)) := fun R z => by
    simp only [P, edgesum, Finset.sum_singleton]
  simp_rw [hrew]
  refine blur_cs_single v a ha P Q ?_ ?_ (by positivity) ?_
  · intro R z z' x hlt hp
    unfold P at hp ⊢
    rw [← hlt b hba, ← Grouped.same w a hw he _ _ hlt]
    exact hp
  · intro R z x hp d
    refine ⟨label x (v.get R z b), hp, fun i => ?_⟩
    have hcon := pair_sub_widen x (v.get R z b) d i
    have htag : flatMarks (label x (v.get R z b)) i =
        fun p => wordTag (qWord (Rectangle.pair (x + widen d) (v.get R z b) i + (d i).val)) p.1 p.2 := by
      funext p
      change Rectangle.tag (Rectangle.pair x (v.get R z b) i) p.1 p.2 = _
      rw [tag_congr hcon, tag_eq_wordTag]
    rw [htag]
    have hdi : (d i).val < 22272 := (d i).isLt
    rcases qWord_add_small (Rectangle.pair (x + widen d) (v.get R z b) i) (δ := (d i).val) (by omega) with hq | ⟨hr, hq⟩
    · exact Or.inl (by rw [hq])
    · exact Or.inr ⟨by omega, by rw [hq]⟩
  · intro R z
    let cov : Suffix → Word → (Fin 7 × Bool → ZMod 2) → Prop := fun i yi z0 =>
      let u := -(yi.val : ℤ) - ((v.get R z b i).val : ℤ)
      (z0 = fun p => wordTag (qWord u) p.1 p.2) ∨
      (262144 - 22272 ≤ (rWord u).val ∧ z0 = fun p => wordTag (qWord u + 1) p.1 p.2)
    let cnt : Suffix → Word → (Fin 7 × Bool → ZMod 2) → ℝ := fun i yi z0 =>
      let u := -(yi.val : ℤ) - ((v.get R z b i).val : ℤ)
      flag (z0 = fun p => wordTag (qWord u) p.1 p.2) +
      flag (262144 - 22272 ≤ (rWord u).val ∧ z0 = fun p => wordTag (qWord u + 1) p.1 p.2)
    have hsc := space_cover_le_targets w (v.get R z) cov cnt
      (fun _ _ _ => add_nonneg (flag_nonneg _) (flag_nonneg _))
      (fun _ _ _ => flag_union id)
    refine hsc.trans ?_
    let μ : Suffix → (Fin 7 × Bool → ZMod 2) → ℝ := fun i z0 => 𝔼 x : Word, cnt i x z0
    have hμ_eq : ∀ i z0, μ i z0 = (1111 / 1024 : ℝ) * 𝔼 q : Fin 16384, flag (z0 = fun p => wordTag q p.1 p.2) := by
      intro i z0
      unfold μ cnt
      rw [Finset.expect_add_distrib]
      have heq1 : (𝔼 x : Word, flag (z0 = fun p => wordTag (qWord (-(x.val : ℤ) - ((v.get R z b i).val : ℤ))) p.1 p.2)) =
          𝔼 q : Fin 16384, flag (z0 = fun p => wordTag q p.1 p.2) := by
        have htr := Fintype.expect_equiv (qrEquiv ((v.get R z b i).val : ℤ))
          (fun x : Word => flag (z0 = fun p => wordTag (qWord (-(x.val : ℤ) - ((v.get R z b i).val : ℤ))) p.1 p.2))
          (fun p : Fin 16384 × Fin 262144 => flag (z0 = fun t => wordTag p.1 t.1 t.2))
          (fun _ => rfl)
        rw [htr, ← Finset.univ_product_univ, Finset.expect_product]
        simp only [Fintype.expect_const]
      have heq2 : (𝔼 x : Word, flag (262144 - 22272 ≤ (rWord (-(x.val : ℤ) - ((v.get R z b i).val : ℤ))).val ∧
            z0 = fun p => wordTag (qWord (-(x.val : ℤ) - ((v.get R z b i).val : ℤ)) + 1) p.1 p.2)) =
          (87 / 1024 : ℝ) * 𝔼 q : Fin 16384, flag (z0 = fun p => wordTag q p.1 p.2) := by
        have htr := Fintype.expect_equiv (qrEquiv ((v.get R z b i).val : ℤ))
          (fun x : Word => flag (262144 - 22272 ≤ (rWord (-(x.val : ℤ) - ((v.get R z b i).val : ℤ))).val ∧
            z0 = fun p => wordTag (qWord (-(x.val : ℤ) - ((v.get R z b i).val : ℤ)) + 1) p.1 p.2))
          (fun p : Fin 16384 × Fin 262144 => flag (262144 - 22272 ≤ p.2.val ∧ z0 = fun t => wordTag (p.1 + 1) t.1 t.2))
          (fun _ => rfl)
        rw [htr, ← Finset.univ_product_univ, Finset.expect_product]
        have hsplit : ∀ (q : Fin 16384) (r : Fin 262144),
            flag (262144 - 22272 ≤ r.val ∧ z0 = fun t => wordTag (q + 1) t.1 t.2) =
            flag (262144 - 22272 ≤ r.val) * flag (z0 = fun t => wordTag (q + 1) t.1 t.2) := by
          intro q r; by_cases h1 : 262144 - 22272 ≤ r.val <;> by_cases h2 : z0 = fun t => wordTag (q + 1) t.1 t.2 <;>
            simp [flag, h1, h2]
        simp_rw [hsplit, ← Finset.expect_mul, ← Finset.mul_expect]
        have hshift : (𝔼 q : Fin 16384, flag (z0 = fun t => wordTag (q + 1) t.1 t.2)) =
            𝔼 q : Fin 16384, flag (z0 = fun t => wordTag q t.1 t.2) :=
          Fintype.expect_equiv (Equiv.addRight (1 : Fin 16384)) _ _ fun _ => rfl
        have hrcnt : (𝔼 r : Fin 262144, flag (262144 - 22272 ≤ r.val)) = (87 / 1024 : ℝ) := by
          rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
          have hcard : (∑ r : Fin 262144, flag (262144 - 22272 ≤ r.val)) = 22272 := by
            have h1 : (∑ r : Fin 262144, flag (262144 - 22272 ≤ r.val)) =
                ((Finset.univ.filter (fun r : Fin 262144 => 262144 - 22272 ≤ r.val)).card : ℝ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun r _ => by unfold flag; split <;> simp
            rw [h1]
            have h2 : (Finset.univ.filter (fun r : Fin 262144 => 262144 - 22272 ≤ r.val)).card = 22272 := by
              have hbij : (Finset.univ.filter (fun r : Fin 262144 => 262144 - 22272 ≤ r.val)) =
                  (Finset.univ : Finset (Fin 22272)).image (fun k => ⟨239872 + k.val, by have := k.isLt; omega⟩) := by
                ext r
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro hr
                  have hrl := r.isLt
                  exact ⟨⟨r.val - 239872, by omega⟩, Fin.ext (by dsimp only; omega)⟩
                · rintro ⟨k, hk⟩
                  have hkv := congrArg Fin.val hk
                  dsimp only at hkv; omega
              rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
                have hkv := congrArg Fin.val h; dsimp only at hkv; omega)),
                  Finset.card_univ, Fintype.card_fin]
            exact_mod_cast h2
          rw [hcard]; norm_num
        rw [hshift, hrcnt, mul_comm]
      rw [heq1, heq2]; ring
    rcases targets_fourier_le w (v.get R z) μ (fun i z0 => Finset.expect_nonneg fun _ _ => add_nonneg (flag_nonneg _) (flag_nonneg _))
      with ⟨W, hdimW, hfour⟩
    refine hfour.trans ?_
    have hwalsh : ∀ i ξ, |∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0| =
        (1111 / 1024 : ℝ) * ∏ r : Fin 7, |(hat1Int (pack2 (fun b => ξ (r, b))) : ℝ) / 4| := by
      intro i ξ
      have hs : (∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0) =
          (1111 / 1024 : ℝ) * (𝔼 q : Fin 16384, chi ξ (fun p => wordTag q p.1 p.2)) := by
        simp_rw [hμ_eq i, mul_assoc]
        rw [← Finset.mul_sum]
        congr 1
        have hsw : (∑ z0 : Fin 7 × Bool → ZMod 2, (𝔼 q : Fin 16384, flag (z0 = fun p => wordTag q p.1 p.2)) * chi ξ z0) =
            𝔼 q : Fin 16384, ∑ z0 : Fin 7 × Bool → ZMod 2, flag (z0 = fun p => wordTag q p.1 p.2) * chi ξ z0 := by
          rw [Finset.expect_sum_comm]
          refine Finset.sum_congr rfl fun z0 _ => by rw [Finset.expect_mul]
        rw [hsw]
        refine Finset.expect_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single (fun p => wordTag q p.1 p.2)]
        · rw [flag_true rfl, one_mul]
        · intro z0 _ hz0; rw [flag_false hz0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs, walsh_uniform_wordTag, abs_mul, abs_of_pos (by norm_num), Finset.abs_prod]
    simp_rw [hwalsh, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show switched stock = 394 by rfl, ← Finset.mul_sum]
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (subspace_hat1_bound W hdimW) (by positivity)).trans_eq (mul_comm _ _)

/-- Case 1 (`r = 0 + loop`): `s = {(a, a)}`. -/
theorem branch_loop0 {ρ : Type} [Fintype ρ] [Nonempty ρ]
    (v : Exposure.Trace ρ) (a : ℕ) (w : Finset Op)
    (hw : orderedEdges w) (he : ∀ p ∈ w, p.1 < a) (ha : Seam.ready v a) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧
      edgesum {(a, a)} (v.get R z) ∈ Grouped.targets w (v.get R z))) ≤
      2 ^ 10 * Real.sqrt ((3 / 4 : ℝ) ^ (5516 - w.card) * (1198 / 1024 : ℝ) ^ 394) := by
  let P : RingTape → ρ → Space → Prop :=
    fun R z x => label x x ∈ Grouped.targets w (v.get R z)
  let Q : RingTape → ρ → Space → Prop :=
    fun R z y => ∃ m ∈ Grouped.targets w (v.get R z), ∀ i : Suffix,
      let u := Rectangle.pair y y i
      (flatMarks m i = fun p => wordTag (qWord u) p.1 p.2) ∨
      (262144 - 44544 ≤ (rWord u).val ∧ flatMarks m i = fun p => wordTag (qWord u + 1) p.1 p.2)
  have hrew : ∀ R z, flag (v.ok R z a ∧ edgesum {(a, a)} (v.get R z) ∈ Grouped.targets w (v.get R z)) =
      flag (v.ok R z a ∧ P R z (v.get R z a)) := fun R z => by
    simp only [P, edgesum, Finset.sum_singleton]
  simp_rw [hrew]
  refine blur_cs_single v a ha P Q ?_ ?_ (by positivity) ?_
  · intro R z z' x hlt hp
    unfold P at hp ⊢
    rw [← Grouped.same w a hw he _ _ hlt]
    exact hp
  · intro R z x hp d
    refine ⟨label x x, hp, fun i => ?_⟩
    have hcon := pair_loop_sub_widen x d i
    have htag : flatMarks (label x x) i =
        fun p => wordTag (qWord (Rectangle.pair (x + widen d) (x + widen d) i + (2 * (d i).val : ℕ))) p.1 p.2 := by
      funext p
      change Rectangle.tag (Rectangle.pair x x i) p.1 p.2 = _
      rw [tag_congr hcon, tag_eq_wordTag]; push_cast; rfl
    rw [htag]
    have hdi : (d i).val < 22272 := (d i).isLt
    rcases qWord_add_small (Rectangle.pair (x + widen d) (x + widen d) i) (δ := 2 * (d i).val) (by omega) with hq | ⟨hr, hq⟩
    · exact Or.inl (by rw [hq])
    · exact Or.inr ⟨by omega, by rw [hq]⟩
  · intro R z
    let cov : Suffix → Word → (Fin 7 × Bool → ZMod 2) → Prop := fun _ yi z0 =>
      let u := -(yi.val : ℤ) - (yi.val : ℤ)
      (z0 = fun p => wordTag (qWord u) p.1 p.2) ∨
      (262144 - 44544 ≤ (rWord u).val ∧ z0 = fun p => wordTag (qWord u + 1) p.1 p.2)
    let cnt : Suffix → Word → (Fin 7 × Bool → ZMod 2) → ℝ := fun _ yi z0 =>
      let u := -(yi.val : ℤ) - (yi.val : ℤ)
      flag (z0 = fun p => wordTag (qWord u) p.1 p.2) +
      flag (262144 - 44544 ≤ (rWord u).val ∧ z0 = fun p => wordTag (qWord u + 1) p.1 p.2)
    have hsc := space_cover_le_targets w (v.get R z) cov cnt
      (fun _ _ _ => add_nonneg (flag_nonneg _) (flag_nonneg _))
      (fun _ _ _ => flag_union id)
    refine hsc.trans ?_
    let μ : Suffix → (Fin 7 × Bool → ZMod 2) → ℝ := fun i z0 => 𝔼 x : Word, cnt i x z0
    have hμ_eq : ∀ i z0, μ i z0 = (1198 / 1024 : ℝ) * 𝔼 q : Fin 16384, flag (z0 = fun p => wordTag q p.1 p.2) := by
      intro i z0
      unfold μ cnt
      rw [Finset.expect_add_distrib]
      have hqr : ∀ x : Word,
          qWord (-(x.val : ℤ) - (x.val : ℤ)) = (evenEquiv x).2.1 ∧
          (rWord (-(x.val : ℤ) - (x.val : ℤ))).val = 2 * (evenEquiv x).2.2.val := by
        intro x
        constructor
        · rfl
        · have hd := word_decomp (-(x.val : ℤ) - (x.val : ℤ))
          change (rWord (-(x.val : ℤ) - (x.val : ℤ))).val = 2 * ((rWord (-(x.val : ℤ) - (x.val : ℤ))).val / 2)
          omega
      have heq1 : (𝔼 x : Word, flag (z0 = fun p => wordTag (qWord (-(x.val : ℤ) - (x.val : ℤ))) p.1 p.2)) =
          𝔼 q : Fin 16384, flag (z0 = fun p => wordTag q p.1 p.2) := by
        rw [Fintype.expect_equiv evenEquiv _
          (fun p : Bool × (Fin 16384 × Fin 131072) => flag (z0 = fun t => wordTag p.2.1 t.1 t.2))
          (fun x => by rw [(hqr x).1])]
        rw [← Finset.univ_product_univ, Finset.expect_product]
        simp only [Fintype.expect_const]
        rw [← Finset.univ_product_univ, Finset.expect_product]
        simp only [Fintype.expect_const]
      have heq2 : (𝔼 x : Word, flag (262144 - 44544 ≤ (rWord (-(x.val : ℤ) - (x.val : ℤ))).val ∧
            z0 = fun p => wordTag (qWord (-(x.val : ℤ) - (x.val : ℤ)) + 1) p.1 p.2)) =
          (174 / 1024 : ℝ) * 𝔼 q : Fin 16384, flag (z0 = fun p => wordTag q p.1 p.2) := by
        rw [Fintype.expect_equiv evenEquiv _
          (fun p : Bool × (Fin 16384 × Fin 131072) =>
            flag (262144 - 44544 ≤ 2 * p.2.2.val ∧ z0 = fun t => wordTag (p.2.1 + 1) t.1 t.2))
          (fun x => by rw [(hqr x).1, (hqr x).2])]
        rw [← Finset.univ_product_univ, Finset.expect_product]
        simp only [Fintype.expect_const]
        rw [← Finset.univ_product_univ, Finset.expect_product]
        have hsplit : ∀ (q : Fin 16384) (rh : Fin 131072),
            flag (262144 - 44544 ≤ 2 * rh.val ∧ z0 = fun t => wordTag (q + 1) t.1 t.2) =
            flag (108800 ≤ rh.val) * flag (z0 = fun t => wordTag (q + 1) t.1 t.2) := by
          intro q rh
          have hiff : (262144 - 44544 ≤ 2 * rh.val) ↔ (108800 ≤ rh.val) := by omega
          by_cases h1 : 108800 ≤ rh.val <;> by_cases h2 : z0 = fun t => wordTag (q + 1) t.1 t.2 <;>
            simp [flag, hiff, h1, h2]
        simp_rw [hsplit, ← Finset.expect_mul, ← Finset.mul_expect]
        have hshift : (𝔼 q : Fin 16384, flag (z0 = fun t => wordTag (q + 1) t.1 t.2)) =
            𝔼 q : Fin 16384, flag (z0 = fun t => wordTag q t.1 t.2) :=
          Fintype.expect_equiv (Equiv.addRight (1 : Fin 16384)) _ _ fun _ => rfl
        have hrcnt : (𝔼 rh : Fin 131072, flag (108800 ≤ rh.val)) = (174 / 1024 : ℝ) := by
          rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
          have hcard : (∑ rh : Fin 131072, flag (108800 ≤ rh.val)) = 22272 := by
            have h1 : (∑ rh : Fin 131072, flag (108800 ≤ rh.val)) =
                ((Finset.univ.filter (fun rh : Fin 131072 => 108800 ≤ rh.val)).card : ℝ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun r _ => by unfold flag; split <;> simp
            rw [h1]
            have h2 : (Finset.univ.filter (fun rh : Fin 131072 => 108800 ≤ rh.val)).card = 22272 := by
              have hbij : (Finset.univ.filter (fun rh : Fin 131072 => 108800 ≤ rh.val)) =
                  (Finset.univ : Finset (Fin 22272)).image (fun k => ⟨108800 + k.val, by have := k.isLt; omega⟩) := by
                ext rh
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro h; have := rh.isLt
                  exact ⟨⟨rh.val - 108800, by omega⟩, Fin.ext (by dsimp only; omega)⟩
                · rintro ⟨k, hk⟩; have hkv := congrArg Fin.val hk; dsimp only at hkv; omega
              rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
                have hkv := congrArg Fin.val h; dsimp only at hkv; omega)),
                  Finset.card_univ, Fintype.card_fin]
            exact_mod_cast h2
          rw [hcard]; norm_num
        rw [hshift, hrcnt, mul_comm]
      rw [heq1, heq2]; ring
    rcases targets_fourier_le w (v.get R z) μ (fun i z0 => Finset.expect_nonneg fun _ _ => add_nonneg (flag_nonneg _) (flag_nonneg _))
      with ⟨W, hdimW, hfour⟩
    refine hfour.trans ?_
    have hwalsh : ∀ i ξ, |∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0| =
        (1198 / 1024 : ℝ) * ∏ r : Fin 7, |(hat1Int (pack2 (fun b => ξ (r, b))) : ℝ) / 4| := by
      intro i ξ
      have hs : (∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0) =
          (1198 / 1024 : ℝ) * (𝔼 q : Fin 16384, chi ξ (fun p => wordTag q p.1 p.2)) := by
        simp_rw [hμ_eq i, mul_assoc]
        rw [← Finset.mul_sum]
        congr 1
        have hsw : (∑ z0 : Fin 7 × Bool → ZMod 2, (𝔼 q : Fin 16384, flag (z0 = fun p => wordTag q p.1 p.2)) * chi ξ z0) =
            𝔼 q : Fin 16384, ∑ z0 : Fin 7 × Bool → ZMod 2, flag (z0 = fun p => wordTag q p.1 p.2) * chi ξ z0 := by
          rw [Finset.expect_sum_comm]
          refine Finset.sum_congr rfl fun z0 _ => by rw [Finset.expect_mul]
        rw [hsw]
        refine Finset.expect_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single (fun p => wordTag q p.1 p.2)]
        · rw [flag_true rfl, one_mul]
        · intro z0 _ hz0; rw [flag_false hz0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs, walsh_uniform_wordTag, abs_mul, abs_of_pos (by norm_num), Finset.abs_prod]
    simp_rw [hwalsh, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show switched stock = 394 by rfl, ← Finset.mul_sum]
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (subspace_hat1_bound W hdimW) (by positivity)).trans_eq (mul_comm _ _)

end Circuit.FringeWide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

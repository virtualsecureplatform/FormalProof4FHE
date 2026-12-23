import FormalProof4FHE.LWE.GSWOneCircularTangentPath
import FormalProof4FHE.LWE.GSWOneCircularTangentTilt
import FormalProof4FHE.LWE.GSWOneCircularTangentSuffix

/-! # Conditional bounds along the scalar path without reducing the LWE dimension -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path.Initial
open Recycle Restriction Prediction GSWSelfKey Extrapolate

variable {q d : ℕ} [NeZero q] (p : ℕ)
abbrev Coins (q d p : ℕ) := Fin (p+1) × Bits p × Vec q d

def initialBits (s : Bits d) : Bits p :=
  fun i ↦ if h : i.val < d then s ⟨i.val,h⟩ else false

def offset (b : Bits p) (j : Fin (p+1)) (w : Vec q d) : Vec q d :=
  fun i ↦ if h : i.val < j.val then
    -binaryEmbed b ⟨i.val, by omega⟩ else w i

def draw (c : Coins q d p) := offset p c.2.1 c.1 c.2.2

omit [NeZero q] in
theorem matched (s : Bits d) (j : Fin (p+1)) (w : Vec q d) :
    offset p (initialBits p s) j w + binaryEmbed s = keep j.val (w + binaryEmbed s) := by
  funext i
  by_cases h : i.val < j.val
  · simp [offset, keep, initialBits, h, binaryEmbed, i.isLt]
  simp [offset, keep, h]

variable (χ : ProbComp (ZMod q)) (a : ℕ)
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

noncomputable def power (j : ℕ) :=
  𝔼 s : Bits d, 𝔼 w : Vec q d, (Twin.bias χ a K s (keep j w))^2

noncomputable def cost :=
  LearningWithErrors.realAdvantage (binary d (d.choose 2 + d.choose 2) χ)
    (Twin.test a K (draw (q := q) (d := d) p))

theorem select {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ i, 0 ≤ f i) (i : α) :
    f i ≤ Fintype.card α * (𝔼 j, f j) := by
  rw [Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ (by positivity)]
  exact Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_univ i)

theorem bound :
    (𝔼 j : Fin (p+1), power χ a K j.val) ≤ 2^p * (4 * cost p χ a K) := by
  rw [cost, ← Twin.exact_energy, Twin.energy, ← Finset.univ_product_univ,
    Finset.expect_product, Finset.mul_expect]
  refine Finset.expect_le_expect fun j _ ↦ ?_
  rw [← Finset.univ_product_univ, Finset.expect_product]
  let f := fun (s : Bits d) (b : Bits p) (w : Vec q d) ↦
    (Twin.bias χ a K s (offset p b j w + binaryEmbed s))^2
  change _ ≤ 2^p * (𝔼 b, 𝔼 w, 𝔼 s, f s b w)
  have he : (𝔼 b, 𝔼 w, 𝔼 s, f s b w) = 𝔼 s, 𝔼 b, 𝔼 w, f s b w := by
    rw [Finset.expect_comm (f := fun s b ↦ 𝔼 w, f s b w)]
    exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_comm _ _ _
  rw [he, Finset.mul_expect, power]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have hm : (𝔼 w, (Twin.bias χ a K s (keep j.val w))^2) = 𝔼 w, f s (initialBits p s) w := by
    symm
    refine Fintype.expect_equiv (Equiv.addRight (binaryEmbed s : Vec q d)) _ _ fun w ↦ ?_
    simp only [f, matched, Equiv.coe_addRight]
  rw [hm]
  simpa only [Bits, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat] using select (fun b ↦ 𝔼 w, f s b w)
      (fun b ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _) (initialBits p s)

local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "E" => Prefix.splitAt (le_refl d)

noncomputable def signedGap (j : ℕ) :=
  (Pr[= true | stage E χ a K j]).toReal - score ($ᵗ Raw) K

theorem signed_eq (j : ℕ) :
    signedGap χ a K j = 𝔼 s : Bits d, 𝔼 w : Vec q d, Twin.bias χ a K s (keep j w) := by
  rw [Finset.expect_comm]
  simp_rw [Twin.marginal]
  unfold signedGap stage vector value score
  simp_rw [Digit.Suffix.full]
  rw [probOutput_bind_bind_swap, BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
    Fintype.expect_eq_sum_div_card]

theorem squared (j : ℕ) : (signedGap χ a K j)^2 ≤ power χ a K j := by
  rw [signed_eq]
  refine (mean_square _).trans (Finset.expect_le_expect fun s _ ↦ mean_square _)

theorem total :
    (∑ j : Fin (p+1), power χ a K j.val) ≤
      (((p+1:ℕ):ℝ) * 2^p * 4) * cost p χ a K := by
  have he := bound p χ a K
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    div_le_iff₀ (by positivity)] at he
  exact he.trans_eq (by ring)

theorem last (j : ℕ) (hj : d ≤ j+1) : signedGap χ a K j = value a χ K 0 := by
  have he : shift a K 0 = K := by
    have hz : outer a (0 : Vec q d) = 0 := by ext; simp [outer]
    funext X
    simp [shift, hz]
  unfold signedGap value score
  rw [probOutput_congr rfl (end_eq E χ a K j hj), he]

noncomputable def tailGap (r : ℕ) :=
  let H := fun j ↦ stage E χ a K (p+j)
  (adjacent r H 0).boolDistAdvantage (adjacent r H 1)

theorem remaining (r : ℕ) (hr : d = p+r+2) :
    |signedGap χ a K p - value a χ K 0| =
      ((r+1:ℕ):ℝ) * tailGap p χ a K r := by
  rw [← last χ a K (p+(r+1)) (by omega), tailGap, ← telescope]
  unfold signedGap ProbComp.boolDistAdvantage
  rw [sub_sub_sub_cancel_right, add_zero]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path.Initial

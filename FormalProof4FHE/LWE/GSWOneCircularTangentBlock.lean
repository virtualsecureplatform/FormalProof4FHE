import FormalProof4FHE.LWE.GSWOneCircularTangentInitialFamily

/-! # Sharing the sampled prefix in a two-batch binary LWE simulation -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path.Block
open Recycle Restriction Prediction GSWSelfKey Extrapolate

variable {q d h n : ℕ} [NeZero q] (e : Fin h ⊕ Fin (d-h) ≃ Fin d)
  (χ : ProbComp (ZMod q))

section Padding
variable (b : Bits (d-h)) (T : BatchTranscript (ZMod q) d n → ProbComp Bool)
local notation "Raw" => BatchTranscript (ZMod q) d n
local notation "Small" => BatchTranscript (ZMod q) h n

def pad (X : Small) : ProbComp Bool := do
  let B ← $ᵗ Masks q (d-h) n
  T (masks e (X.1,B), X.2 + vecMul (binaryEmbed b) B)

theorem pad_real (x : Bits h) :
    evalDist (Twin.fixed χ n x >>= pad e b T) =
      evalDist (Twin.fixed χ n (join e Bool (x,b)) >>= T) := by
  simp only [Twin.fixed, pad, bind_assoc, pure_bind]
  conv_rhs => rw [← split_draw (masks e)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  rw [joined, add_right_comm]

theorem pad_uniform :
    evalDist (($ᵗ Small) >>= pad e b T) = evalDist (($ᵗ Raw) >>= T) := by
  unfold pad
  rw [← split_draw (Equiv.refl Small)]
  conv_rhs => rw [← split_draw (Equiv.refl Raw), ← split_draw (masks e)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  let E := Equiv.addRight (vecMul (binaryEmbed b) B)
  exact evalDist_bind_bijective_uniform_cross E E.bijective
    (fun y ↦ T (masks e (A,B),y))

theorem pad_delta (x : Bits h) :
    delta (Twin.fixed χ n x) ($ᵗ Small) (pad e b T) =
      delta (Twin.fixed χ n (join e Bool (x,b))) ($ᵗ Raw) T := by
  unfold delta score
  rw [probOutput_congr rfl (pad_real e χ b T x), probOutput_congr rfl (pad_uniform e b T)]
end Padding

variable (hh : h ≤ d) (a : ℕ)
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)
local notation "N" => d.choose 2
local notation "E" => Digit.Suffix.layout hh

def trial (j : ℕ) := Color.mix fun b : Bits (d-h) ↦ Color.mix fun w : Vec q d ↦
  Twin.check (pad E b (Twin.translate a K (keep j w - known E b)))

omit [NeZero q] in
theorem offset (j : ℕ) (hj : j ≤ d-h) (x : Bits h) (b : Bits (d-h)) (w : Vec q d) :
    keep j w - known E b + binaryEmbed (join E Bool (x,b)) =
      keep j (w + hidden E x) := by
  rw [Restriction.split, sub_add_add_cancel]
  funext i
  obtain ⟨v,rfl⟩ := (Digit.Suffix.layout hh).surjective i
  cases v with
  | inl i =>
    have hn : ¬ (E (.inl i)).val < j := by rw [Digit.Suffix.left]; omega
    simp [keep, hn]
  | inr i => simp [keep, Restriction.hidden, join]

local notation "S" => LearningWithErrors.distr (binary h (N+N) χ)
local notation "U" => LearningWithErrors.uniformDistr (binary h (N+N) χ)

theorem stage_power (j : ℕ) (hj : j ≤ d-h) :
    delta S U (trial hh a K j) = Initial.power χ a K j / 4 := by
  simp only [trial, Color.mix_delta, Twin.conditional_square, pad_delta,
    Twin.translate_delta, offset hh j hj]
  let f := fun (s : Bits d) (w : Vec q d) ↦ (Twin.bias χ a K s (keep j w))^2
  have ha (b : Bits (d-h)) :
      (𝔼 w, 𝔼 x, f (join E Bool (x,b)) (w + hidden E x) / 4) =
      𝔼 x, 𝔼 w, f (join E Bool (x,b)) w / 4 := by
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    exact Fintype.expect_equiv (Equiv.addRight (hidden E x : Vec q d)) _ _ fun _ ↦ rfl
  have hb : (𝔼 b, 𝔼 w, 𝔼 x, f (join E Bool (x,b)) (w + hidden E x) / 4) =
      𝔼 s, 𝔼 w, f s w / 4 := by
    simp_rw [ha]
    rw [Finset.expect_comm, ← Finset.expect_product (f := fun t ↦ 𝔼 w, f (join E Bool t) w / 4), Finset.univ_product_univ]
    exact Fintype.expect_equiv (join E Bool) _ _ fun _ ↦ rfl
  unfold f at hb
  unfold Initial.power
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div] at hb ⊢
  convert hb using 1 <;> ring

def test := Color.mix fun j : Fin (d-h+1) ↦ trial hh a K j.val

noncomputable def cost :=
  LearningWithErrors.realAdvantage (binary h (N+N) χ) (test hh a K)

theorem exact :
    (𝔼 j : Fin (d-h+1), Initial.power χ a K j.val) = 4 * cost χ hh a K := by
  have he : delta S U (test hh a K) =
      (𝔼 j : Fin (d-h+1), Initial.power χ a K j.val) / 4 := by
    rw [test, Color.mix_delta]
    simp_rw [fun j : Fin (d-h+1) ↦ stage_power χ hh a K j.val (by omega)]
    simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
    ring
  have hn : 0 ≤ (𝔼 j : Fin (d-h+1), Initial.power χ a K j.val) :=
    Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
      Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  rw [cost, advantage_eq_boolDistAdvantage]
  change _ = 4 * |delta S U (test hh a K)|
  rw [he, abs_of_nonneg (by positivity)]
  ring

/-- The choice is only used in the bound. The LWE algorithm never queries it. -/
noncomputable def selected (J : Bits d → Vec q d → Fin (d-h+1)) :=
  𝔼 s, 𝔼 w, Twin.bias χ a K s (keep (J s w).val w)

theorem adaptive (J : Bits d → Vec q d → Fin (d-h+1)) :
    (selected χ a K J)^2 ≤ ((d-h+1 : ℕ) : ℝ) * 4 * cost χ hh a K := by
  rw [mul_assoc, ← exact χ hh a K]
  unfold selected
  refine (mean_square _).trans ?_
  let f := fun (s : Bits d) (w : Vec q d) (j : Fin (d-h+1)) ↦
    (Twin.bias χ a K s (keep j.val w))^2
  have he : (𝔼 j : Fin (d-h+1), Initial.power χ a K j.val) =
      𝔼 s, 𝔼 w, 𝔼 j, f s w j := by
    unfold Initial.power
    rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_comm _ _ _
  rw [he, Finset.mul_expect]
  refine Finset.expect_le_expect fun s _ ↦ (mean_square _).trans ?_
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun w _ ↦ ?_
  simpa only [Fintype.card_fin] using
    Initial.select (f s w) (fun _ ↦ sq_nonneg _) (J s w)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path.Block

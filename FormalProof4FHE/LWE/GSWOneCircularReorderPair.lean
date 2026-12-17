import FormalProof4FHE.LWE.GSWOneCircularReorderPins

/-! # Conditional swap bounds for a pair in a shuffled environment -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.PairOrder
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView Direct.Complement

variable {q n d : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (M+M)


variable (e : Fin d ⊕ Fin (n-d) ≃ Fin n)


local notation "P" => Equiv.Perm (Fin d)

noncomputable def response (s : Bits n) (σ : P) :=
  effect χ g p D s (s ∘ extend e σ)

noncomputable def width (s : Bits n) :=
  𝔼 σ, |response χ g p D e s σ|

noncomputable def averageWidth := 𝔼 s, width χ g p D e s

theorem width_bound :
    (averageWidth χ g p D e)^2 ≤ 16*((d:ℝ)+1) *
      LearningWithErrors.realAdvantage (binary d (M+M) χ) (trial g p D e) := by
  have hb : (averageWidth χ g p D e)^2 ≤ ((d:ℝ)+1) * 𝔼 s, mass χ g p D e s := by
    rw [averageWidth,Finset.mul_expect]
    refine (mean_square _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
    refine (mean_square _).trans ?_
    simp only [sq_abs,response,permuted]
    exact orbit_bound ((join e Bool).symm s).1
      (fun y ↦ (effect χ g p D s (fill e s y))^2) (fun _ ↦ sq_nonneg _)
  rw [advantage_eq_boolDistAdvantage]
  change _ ≤ _ * |delta _ _ (trial g p D e)|
  rw [Block.identity]
  refine hb.trans ?_
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left (le_abs_self ((𝔼 s, mass χ g p D e s) /16))
      (by positivity : (0:ℝ) ≤ 16*((d:ℝ)+1)))

noncomputable def swapGap (s : Bits n) (i j : Fin d) (σ : P) :=
  response χ g p D e s (Equiv.swap i j * σ) - response χ g p D e s σ

theorem equal_bits (s : Bits n) (i j : Fin d) (σ : P)
    (h : s (e (.inl i)) = s (e (.inl j))) :
    swapGap χ g p D e s i j σ = 0 := by
  have he : s ∘ extend e (Equiv.swap i j * σ) = s ∘ extend e σ := by
    rw [permuted,permuted]
    congr 1
    funext x
    exact Equiv.apply_swap_eq_self (v := fun u ↦ s (e (.inl u))) h (σ x)
  rw [swapGap,response,response,he,sub_self]

theorem shuffled (s : Bits n) (i j : Fin d) (σ : P) :
    (𝔼 ρ, |swapGap χ g p D e s i j (keep i j ρ * σ)|) ≤
      2 * (d:ℝ)^2 * width χ g p D e s := by
  let F := fun π ↦ |response χ g p D e s π|
  have h (π : P) := keep_bound i j π F (fun _ ↦ abs_nonneg _)
  rw [two_mul,add_mul]
  refine le_trans ?_ (add_le_add (h (Equiv.swap i j * σ)) (h σ))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun ρ _ ↦ ?_
  rw [← mul_assoc,commute,mul_assoc]
  exact abs_sub _ _

theorem adaptive (i j : Bits n → Fin d) (σ : Bits n → P) :
    (𝔼 s, 𝔼 ρ, |swapGap χ g p D e s (i s) (j s) (keep (i s) (j s) ρ * σ s)|) ≤
      2 * (d:ℝ)^2 * averageWidth χ g p D e := by
  rw [averageWidth,Finset.mul_expect]
  exact Finset.expect_le_expect fun s _ ↦ shuffled χ g p D e s (i s) (j s) (σ s)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.PairOrder

import FormalProof4FHE.LWE.GSWOneCircularMaskSubspace

/-! # Interactive tests on masks and bodies of the original stored view -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask
open Restriction GSWSampling

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "V" => (Fin M → ZMod q)
local notation "E" => EuclideanSpace ℝ V

noncomputable def response (A : Mat) (x : V) :=
  2 * (Pr[= true | liftObserver g n p D (A,x)]).toReal - 1

theorem convolve (A : Mat) (x : V) :
    centered g p χ D A x =
      ∑ e, Pr[= e | ProbComp.sampleIID M χ].toReal * response g p D A (x + e) := by
  have hu : ∑ e, Pr[= e | ProbComp.sampleIID M χ].toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ ↦ probOutput_ne_top),
      sum_probOutput_eq_one (by simp), ENNReal.toReal_one]
  change 2 * smooth g p χ D A x - 1 = _
  unfold smooth
  rw [probOutput_bind_eq_sum_fintype, ENNReal.toReal_sum (fun _ _ ↦
    ENNReal.mul_ne_top probOutput_ne_top probOutput_ne_top)]
  simp only [ENNReal.toReal_mul, response, mul_sub, mul_one, Finset.sum_sub_distrib,
    hu, Finset.mul_sum]
  exact congrArg (· - (1:ℝ)) (Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _)

theorem separated {ι : Type} [Fintype ι] (a : Mat → ι → ℝ) (b : ι → V → ℝ)
    (h : ∀ A x, response g p D A x = ∑ i, a A i * b i x) :
    (advantage g n p χ D)^2 ≤ (Fintype.card ι : ℝ) / 2^n := by
  let B := fun i ↦ (WithLp.toLp 2 fun x : V ↦
    ∑ e, Pr[= e | ProbComp.sampleIID M χ].toReal * b i (x+e) : E)
  let U := Submodule.span ℝ (Set.range B)
  refine (low_rank g p χ D U fun A ↦ ?_).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (finrank_range_le_card (R := ℝ) B))
      (by positivity))
  have he : centered g p χ D A = ∑ i, a A i • B i := by
    ext x
    change centered g p χ D A x = EuclideanSpace.proj x (∑ i, a A i • B i)
    rw [convolve, map_sum]
    simp only [h, Finset.mul_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = a A i * ∑ e, Pr[= e | ProbComp.sampleIID M χ].toReal * b i (x+e)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [he]
  exact Submodule.sum_mem U fun i _ ↦ U.smul_mem _
    (Submodule.subset_span (Set.mem_range_self i))

/-- A branch may query either side. The continuation may depend on the answer.
The index counts leaves. Each leaf allows a product of two local functions. -/
inductive Protocol {α β : Type} : ℕ → (α → β → ℝ) → Prop where
  | leaf (a : α → ℝ) (b : β → ℝ) : Protocol 1 (fun x y ↦ a x * b y)
  | left {l r f g} (c : α → Bool) (u : Protocol l f) (v : Protocol r g) :
      Protocol (l+r) (fun x y ↦ if c x then f x y else g x y)
  | right {l r f g} (c : β → Bool) (u : Protocol l f) (v : Protocol r g) :
      Protocol (l+r) (fun x y ↦ if c y then f x y else g x y)

theorem Protocol.expand {α β : Type} {L : ℕ} {f : α → β → ℝ} (tree : Protocol L f) :
    ∃ (a : α → Fin L → ℝ) (b : Fin L → β → ℝ), ∀ x y, f x y = ∑ i, a x i * b i y := by
  induction tree with
  | leaf a b => exact ⟨fun x _ ↦ a x, fun _ ↦ b, by simp⟩
  | left c _ _ hu hv =>
    obtain ⟨a,b,ha⟩ := hu
    obtain ⟨d,e,hd⟩ := hv
    refine ⟨fun x ↦ Fin.addCases (fun i ↦ if c x then a x i else 0)
      (fun i ↦ if c x then 0 else d x i), Fin.addCases b e, fun x y ↦ ?_⟩
    rw [Fin.sum_univ_add]
    cases h : c x <;> simp [h, ha, hd]
  | right c _ _ hu hv =>
    obtain ⟨a,b,ha⟩ := hu
    obtain ⟨d,e,hd⟩ := hv
    refine ⟨fun x ↦ Fin.addCases (a x) (d x), Fin.addCases
      (fun i y ↦ if c y then b i y else 0) (fun i y ↦ if c y then 0 else e i y),
      fun x y ↦ ?_⟩
    rw [Fin.sum_univ_add]
    cases h : c y <;> simp [h, ha, hd]

theorem interactive {L : ℕ} (tree : Protocol L (response g p D)) :
    (advantage g n p χ D)^2 ≤ (L : ℝ) / 2^n := by
  obtain ⟨a,b,h⟩ := tree.expand
  simpa only [Fintype.card_fin] using separated g p χ D a b h

end FormalProof4FHE.LWE.GSWOneCircular.Mask

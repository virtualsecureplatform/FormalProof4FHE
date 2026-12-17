import FormalProof4FHE.LWE.GSWOneCircularReorderCompile

/-! # The block comparison from polynomial-size Boolean circuit hardness -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def width (k : ℕ) := scale k ^ 2

abbrev Input (d : ℕ → ℕ) (k : ℕ) :=
  BatchTranscript (ZMod (modulus k)) (d k) (count k + count k)

def inputs (d : ℕ → ℕ) (k : ℕ) : Signals (Input d k) :=
  batch (modulus k) (d k) (count k + count k) (width k)

noncomputable def cost (d : ℕ → ℕ) (k : ℕ) (f : Input d k → Bool) :=
  LearningWithErrors.realAdvantage (binary (d k) (count k + count k) (narrow k))
    (fun x ↦ pure (f x))

/-- Ordinary narrow binary LWE on twice the joint sample count.
No GSW encryption or challenge-dependent advice is supplied. -/
def Hard (d : ℕ → ℕ) : Prop :=
  ∀ (P : Polynomial ℕ) (f : ∀ k, Input d k → Bool),
    (∀ k, Builds (inputs d k) {f k} (P.eval k)) →
    negligible (fun k ↦ ENNReal.ofReal (cost d k (f k)))

def Small (D : ∀ k, ViewObserver k) (P : Polynomial ℕ) : Prop :=
  ∀ k, Mixture (stored (native k) (publicSamples k) (dimension k) (width k)) (D k) (P.eval k)

noncomputable def budget (P : Polynomial ℕ) :=
  2 * ((Flip.Original.size + 1) * rowPolynomial *
    (Polynomial.X + 1)^2 * (Polynomial.X + 1)^2 + P) + 1

theorem budget_eval (P : Polynomial ℕ) (k : ℕ) :
    (budget P).eval k = 2 * ((dimension k + 1) * count k * width k * width k + P.eval k) + 1 := by
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Flip.Original.size_eq,rowPolynomial_eval]
  rfl

variable {d : ℕ → ℕ} (h : ∀ k, d k ≤ dimension k) (D : ∀ k, ViewObserver k)
  {P : Polynomial ℕ}

theorem reduction (hd : Small D P) (k : ℕ) :
    ∃ f : Input d k → Bool, Builds (inputs d k) {f} ((budget P).eval k) ∧
      4 * doubleCost h D k ≤ cost d k f := by
  obtain ⟨z,hz⟩ := dominates h D k
  have hq : modulus k = 2 ^ width k := by unfold modulus width; rfl
  have hc := compile (native k) (publicSamples k) (D k) (Prefix.splitAt (h k)) hq z (hd k)
  let L := binary (d k) (count k + count k) (narrow k)
  obtain ⟨f,hf,hf'⟩ := fix _ hc (LearningWithErrors.distr L) (LearningWithErrors.uniformDistr L)
  rw [budget_eval]
  refine ⟨f,hf,hz.trans ?_⟩
  rw [expense,cost,advantage_eq_boolDistAdvantage,advantage_eq_boolDistAdvantage]
  exact hf'

theorem transfer (hd : Small D P) (hl : Hard d) :
    negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k)) := by
  choose f hf hb using reduction h D hd
  refine negligible_of_le ?_ (hl (budget P) f hf)
  intro k
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 ≤ doubleCost h D k := by
    rw [doubleCost,advantage_eq_boolDistAdvantage]
    exact abs_nonneg _
  linarith [hb k]

theorem circular_iff (hd : Small D P) (hl : Hard d) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |Diagonal.high h D k|) :=
  Diagonal.circular_iff_high h D (transfer h D hd hl)

theorem cubic_iff (hd : Small D P) (hl : Hard cubic) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |Diagonal.high fits D k|) :=
  circular_iff fits D hd hl

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

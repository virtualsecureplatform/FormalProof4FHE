import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstMeasurements

/-! # Preserving all public masks while translating the quadratic part -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)


variable (k : ℕ) {T : Type} (read : Batch k → T)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)




open Correction.Affine (cross applyShift genuine response)

variable {r : ℕ} (W : T → Plan k r) (f : Guess k)

noncomputable def failures (t : T) := Finset.univ.filter (bad k (W t))

def baseline (s : Secret k) (e : Body k) (A : Table k) : Batch k :=
  (A,binaryEmbed s ᵥ* A + e) + applyShift k (genuine k) s

def original (s : Secret k) (e : Body k) (A : Table k) : Batch k :=
  baseline k s e A + (0,cross k s)

theorem shift_eq (s : Secret k) (e : Body k) (A Z : Table k)
    (h : binaryEmbed s ᵥ* Z = cross k s) :
    baseline k s e (A+Z) = (A+Z,(original k s e A).2) := by
  simp only [original,baseline,applyShift,Prod.mk_add_mk,add_zero,vecMul_add,h]
  congr 1
  abel

/-- The reader may additionally see the entire mask at any column with
zero quadratic contribution. Only preservation of correct answers is used. -/
def stable (s : Secret k) (X : Batch k) : Prop :=
  ∀ Z, invisible k (W (read X)) Z → binaryEmbed s ᵥ* Z = cross k s →
    (∀ j, cross k s j = 0 → ∀ i, Z i j = 0) →
    f (save (X.1+Z,X.2)) = s

theorem inject_masks (hm : measured k read W)
    (s : Secret k) (e : Body k) :
    expectation ($ᵗ Table k) (fun A ↦
      if f (save (original k s e A)) = s ∧ stable k read W f s (original k s e A) ∧
        s ∉ failures k W (read (original k s e A))
      then (1:ℝ) else 0) ≤
    expectation ($ᵗ Table k) (fun A ↦
      if f (save (baseline k s e A)) = s then (1:ℝ) else 0) := by
  have ex (t : T) : ∃ Z : Table k, s ∉ failures k W t →
      binaryEmbed s ᵥ* Z = cross k s ∧ invisible k (W t) Z ∧
      ∀ j, cross k s j = 0 → ∀ i, Z i j = 0 := by
    by_cases h : bad k (W t) s
    · exact ⟨0,fun hn ↦ (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).elim⟩
    obtain ⟨Z,hz⟩ := absorb k (W t) s h (cross k s)
    exact ⟨Z,fun _ ↦ hz⟩
  choose Z hz using ex
  let t := fun A ↦ read (original k s e A)
  let g := fun A ↦ A + Z (t A)
  have he (A : Table k) : (A,(original k s e A).2) = original k s e A := by
    simp [original,baseline,applyShift]
  have ht (A : Table k) (ha : s ∉ failures k W (t A)) :
      read (baseline k s e (g A)) = t A := by
    obtain ⟨h1,h2,_⟩ := hz _ ha
    unfold g
    rw [shift_eq k s e A _ h1,hm _ _ h2,he]
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div,
    ← Finset.sum_filter,← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn g
  · intro A ha
    obtain ⟨_,_,hw,hn⟩ := Finset.mem_filter.mp ha
    obtain ⟨h1,h2,h3⟩ := hz _ hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    unfold g t
    rw [shift_eq k s e A _ h1]
    have hx := hw _ h2 h1 h3
    have hy : (original k s e A).1 = A := by simp [original,baseline,applyShift]
    rwa [hy] at hx
  intro A ha B hb hab
  have hh : t A = t B := (ht A (Finset.mem_filter.mp ha).2.2.2).symm.trans
    ((congrArg (fun X ↦ read (baseline k s e X)) hab).trans (ht B (Finset.mem_filter.mp hb).2.2.2))
  unfold g at hab
  rw [hh] at hab
  exact add_right_cancel hab

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure

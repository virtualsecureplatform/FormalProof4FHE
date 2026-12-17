import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstDualHardness
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelection

/-! # Uniform SIS with the conditional stored view -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Posterior
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open scoped Classical
variable (k : ℕ)

abbrev Draw := HSeed k × View k

def draw : ProbComp (Draw k) := do
  let H ← $ᵗ HSeed k
  let v ← real (native k) (dimension k) (publicSamples k) (fresh k)
  return (H,v)

def key (x : Draw k) := matrix k x.1 x.2

variable (E : Columns k → View k → Prop)

noncomputable def mass (C : Columns k) :=
  expectation (draw k) fun x ↦ if key k x = C ∧ E C x.2 then (1:ℝ) else 0

/-- A missing fiber gives a failed trial. No sampling cost is assumed. -/
noncomputable def conditional (C : Columns k) :=
  mass k E C / Pr[= C | projected k].toReal

theorem mass_bounds (C : Columns k) :
    0 ≤ mass k E C ∧ mass k E C ≤ Pr[= C | projected k].toReal := by
  have hp : Pr[= C | projected k].toReal =
      expectation (draw k) fun x ↦ if key k x = C then (1:ℝ) else 0 := by
    rw [← RandomCheck.indicator]
    simp only [projected,draw,Span.bind_E,expectation_pure,key]
    rfl
  rw [hp]
  constructor
  · unfold mass expectation
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    dsimp only
    split <;> norm_num
  apply Span.mono_E
  intro x
  split_ifs <;> norm_num
  grind

theorem conditional_bounds (C : Columns k) :
    0 ≤ conditional k E C ∧ conditional k E C ≤ 1 := by
  obtain ⟨ha,hb⟩ := mass_bounds k E C
  exact ⟨div_nonneg ha ENNReal.toReal_nonneg,div_le_one_of_le₀ hb ENNReal.toReal_nonneg⟩

theorem total :
    expectation (projected k) (conditional k E) =
      expectation (draw k) (fun x ↦ if E (key k x) x.2 then (1:ℝ) else 0) := by
  have hm (C : Columns k) : Pr[= C | projected k].toReal * conditional k E C = mass k E C := by
    unfold conditional
    by_cases h : Pr[= C | projected k].toReal = 0
    · obtain ⟨ha,hb⟩ := mass_bounds k E C
      rw [h,zero_mul,le_antisymm (hb.trans_eq h) ha]
    exact mul_div_cancel₀ _ h
  unfold expectation
  simp_rw [hm]
  unfold mass expectation
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (key k x)]
  · simp
  · intro C _ h
    simp [Ne.symm h]
  simp

theorem weighted {X : Type} [Fintype X] (P Q : ProbComp X) (r : X → ℝ)
    (hr : ∀ x, 0 ≤ r x ∧ r x ≤ 1) (ε : ℝ)
    (h : ∀ D : X → ProbComp Bool,
      Pr[= true | P >>= D].toReal - Pr[= true | Q >>= D].toReal ≤ ε) :
    expectation P r - expectation Q r ≤ ε := by
  let D : X → ProbComp Bool := fun x ↦ pure (decide (Pr[= x | Q].toReal ≤ Pr[= x | P].toReal))
  have hd := h D
  rw [PartialSearch.event,PartialSearch.event] at hd
  apply le_trans _ hd
  unfold expectation
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  dsimp only
  rw [← sub_mul,← sub_mul]
  by_cases hx : Pr[= x | Q].toReal ≤ Pr[= x | P].toReal
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hx)
    simpa [D,hx] using (hr x).2
  have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hx)) (hr x).1
  simpa [D,hx] using hn

noncomputable def uniformRate := expectation ($ᵗ Columns k) (conditional k E)

theorem transfer (hk : 3 ≤ k) :
    |expectation (draw k) (fun x ↦ if E (key k x) x.2 then (1:ℝ) else 0) -
      uniformRate k E| ≤ (1/2:ℝ)^k / 2 + (1/2:ℝ)^k := by
  rw [← total,uniformRate,abs_sub_le_iff]
  have h (D : Columns k → ProbComp Bool) :
      |Pr[= true | projected k >>= D].toReal - Pr[= true | ($ᵗ Columns k) >>= D].toReal| ≤
        (1/2:ℝ)^k / 2 + (1/2:ℝ)^k := by
    have he := Correction.Affine.Rigidity.Public.Rows.Projection.finite k D
    rw [ProbComp.boolDistAdvantage] at he
    exact he.trans (add_le_add
      (div_le_div_of_nonneg_right (exponential k _ (entropy k hk).1) (by norm_num))
      (exponential k _ (entropy k hk).2))
  exact ⟨weighted _ _ _ (conditional_bounds k E) _ (fun D ↦ (abs_sub_le_iff.mp (h D)).1),
    weighted _ _ _ (conditional_bounds k E) _ (fun D ↦ (abs_sub_le_iff.mp (h D)).2)⟩

noncomputable def success (f : Guess k) :=
  uniformRate k fun C v ↦ Solves k C (candidate k v (f v))

theorem comparison (f : Guess k) (hk : 3 ≤ k) :
    |jointSuccess k f - success k f| ≤ (1/2:ℝ)^k / 2 + (1/2:ℝ)^k := by
  have h := transfer k (fun C v ↦ Solves k C (candidate k v (f v))) hk
  simp only [draw,Span.bind_E,expectation_pure,key] at h
  exact h

theorem circular_iff (hl : Hard dimension) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (success j (F j))) := by
  rw [circular_iff_joint hl]
  have he := negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
    DiscreteGaussianTail.half_pow_negligible
  constructor <;> intro h B F hf <;>
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (h B F hf) he) <;>
    filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  · apply ENNReal.ofReal_le_ofReal
    have hb := (abs_sub_le_iff.mp (comparison j (F j) hj)).2
    linarith only [hb,show 0 ≤ (1/2:ℝ)^j by positivity]
  apply ENNReal.ofReal_le_ofReal
  have hb := (abs_sub_le_iff.mp (comparison j (F j) hj)).1
  linarith only [hb,show 0 ≤ (1/2:ℝ)^j by positivity]

variable (f : Guess k) (S : Columns k → ProbComp (Solution k))

noncomputable def chanceOn (C : Columns k) :=
  conditional k (fun U v ↦ Solves k U (candidate k v (f v))) C

/-- Conditional success mass on challenges where even a scaled matrix-only
solver falls short. No completion of the stored view is required. -/
noncomputable def uncovered (q : ℕ) :=
  expectation ($ᵗ Columns k) fun C ↦
    if (q:ℝ) * Pr[= true | checkSolution k S C].toReal < chanceOn k f C
    then chanceOn k f C else 0

theorem cover_bounds (q : ℕ) :
    uncovered k f S q ≤ success k f ∧
    success k f ≤ uncovered k f S q + (q:ℝ) * successOn k S ($ᵗ Columns k) := by
  change _ ≤ expectation _ (chanceOn k f) ∧ expectation _ (chanceOn k f) ≤ _
  unfold uncovered successOn
  rw [PartialSearch.event,← expectation_const_mul,← expectation_add]
  constructor
  · apply Span.mono_E
    intro C
    split
    · exact le_rfl
    exact (conditional_bounds k _ C).1
  apply Span.mono_E
  intro C
  split
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
  next h => simpa only [zero_add] using le_of_not_gt h

theorem failure_iff (hl : Hard dimension) (hs : UniformSIS) :
    ¬Circular ↔ ∃ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (B.eval j)) ∧
      ∀ (T : SolverFamily), MatrixCircuit T → ∀ Q : Polynomial ℕ,
        ¬negligible (fun j ↦ ENNReal.ofReal (uncovered j (F j) (T j) (Q.eval j))) := by
  rw [circular_iff hl]
  constructor
  · intro h
    push Not at h
    obtain ⟨B,F,hf,hn⟩ := h
    refine ⟨B,F,hf,?_⟩
    intro T ht Q hu
    apply hn
    refine negligible_of_le ?_ (negligible_ofReal_add hu
      (Lift.Full.Leakage.Slice.Cycle.scaled Q (hs T ht)))
    intro j
    exact ENNReal.ofReal_le_ofReal (cover_bounds j _ _ _).2
  rintro ⟨B,F,hf,h⟩ hc
  let T : SolverFamily := fun _ _ ↦ pure 0
  have ht : MatrixCircuit T := by
    refine ⟨0,fun _ _ ↦ 0,fun _ ↦ rfl,?_⟩
    intro j i
    rw [Polynomial.eval_zero]
    exact Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.constant 0
  apply h T ht 1
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (cover_bounds j _ _ _).1) (hc B F hf)

theorem failure_of_binary (hl : Hard depth) :
    ¬Circular ↔ ∃ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (B.eval j)) ∧
      ∀ (T : SolverFamily), MatrixCircuit T → ∀ Q : Polynomial ℕ,
        ¬negligible (fun j ↦ ENNReal.ofReal (uncovered j (F j) (T j) (Q.eval j))) :=
  failure_iff (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)
    (uniformSIS_of_binary hl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Posterior

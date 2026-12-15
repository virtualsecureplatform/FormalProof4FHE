module
public import FormalProof4FHE.HasteBoots.WhirSearchSurvival

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirSearchWork
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirLogSelection (Case Trace record)
open WhirSharedMachine (shared)
open WhirPreludeCases (logs)
open WhirAdaptiveSearch (Test success)
open WhirAdaptiveInputs (powTest pow_hit pow_local pow_mass passes blockTest block_hit Budget)
open WhirSearchSurvival (Separate maximum average trials)
open scoped Classical
noncomputable section

def nominate (x : Input) : Finset Input := {x}

def Local (test : Input → Test) :=
  ∀ x, ∀ c ∈ (test x).coords, ∃ i, c = .inl (x,i)

theorem separate (test : Input → Test) (loc : Local test) : Separate test := by
  intro x y ne
  apply Finset.disjoint_left.mpr
  intro c hx hy
  obtain ⟨i,rfl⟩ := loc x c hx
  obtain ⟨j,h⟩ := loc y _ hy
  exact ne (Prod.mk.inj (Sum.inl.inj h)).1

variable (p : Program Input)

theorem cap (test : Input → Test) (loc : Local test) (q : ℕ) (cost : Budget p q) :
    maximum test p nominate ≤ q := by
  refine Finset.sup_le fun l hl => ?_
  exact (Finset.card_le_card (WhirAdaptiveInputs.charged_subset p test loc l)).trans (cost l hl)

def price (test : Input → Test) (r : ENNReal) :=
  min (average test p nominate * r) (1 - (1 - r)^maximum test p nominate)

theorem search (test : Input → Test) (loc : Local test)
    (r : ENNReal) (small : r < 1) (rate : ∀ x, law (test x).hit = r) :
    law {w | w ∈ (test (run p (shared w)).run.1).hit} ≤ price p test r := by
  have eq : {w | w ∈ (test (run p (shared w)).run.1).hit} =
      success p nominate test := by ext; simp [success,nominate]
  rw [eq]
  exact WhirSearchSurvival.automatic _ _ _ (separate test loc) r small rate

theorem calibration (b : ℕ) (grind : b = 17 ∨ b = 18) :
    law (passes p (2^(24-b))) ≤ price p (powTest (2^(24-b))) (1 / 2^b) := by
  let cut := 2^(24-b)
  have hc : cut ≤ 256 := by rcases grind with rfl | rfl <;> decide
  have small : (1 : ENNReal) / 2^b < 1 := by
    rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
    rcases grind with rfl | rfl <;> norm_num
  have rate (x : Input) : law (powTest cut x).hit = 1 / 2^b := by
    rw [pow_mass _ _ hc]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    unfold cut
    rcases grind with rfl | rfl <;> norm_num
  simpa only [passes,pow_hit] using search p (powTest cut) (pow_local cut) _ small rate

/-- Any selector pays for its success probability in expected distinct
candidates, including a final guess that was never queried. -/
theorem work (b : ℕ) (grind : b = 17 ∨ b = 18) :
    law (passes p (2^(24-b))) * 2^b ≤ average (powTest (2^(24-b))) p nominate := by
  have h := (calibration p b grind).trans (min_le_left _ _)
  rw [one_div,← div_eq_mul_inv] at h
  exact (ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness))).mp h

theorem geometric (b : ℕ) (grind : b = 17 ∨ b = 18) (q : ℕ) (cost : Budget p q) :
    law (passes p (2^(24-b))) ≤ 1 - (1 - 1 / 2^b)^q := by
  refine (calibration p b grind).trans ((min_le_right _ _).trans ?_)
  exact tsub_le_tsub_left (pow_le_pow_of_le_one zero_le tsub_le_self
    (cap p _ (pow_local _) q cost)) _

theorem finite_search (b : ℕ) (grind : b = 17 ∨ b = 18) :
    law (passes p (2^(24-b))) < 1 := by
  have small : (1 : ENNReal) / 2^b < 1 := by
    rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
    rcases grind with rfl | rfl <;> norm_num
  refine ((calibration p b grind).trans (min_le_right _ _)).trans_lt ?_
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (pow_ne_zero _ (ne_of_gt (tsub_pos_of_lt small)))

open WhirAdaptiveInputs (override_event trigger trigger_local trigger_mass)

theorem override_bound {n : ℕ} (pos : 0 < n) (off : Input → ℕ)
    (needle : Input → Fin n → Byte) (base : Program Case) (exceptional : Input → Program Case) :
    law (WhirLogSelection.failure (WhirAdaptiveInputs.override p off needle base exceptional)) ≤
      law (WhirLogSelection.failure base) + price p (trigger off needle) ((256 : ENNReal)⁻¹ ^ n) := by
  have small : (256 : ENNReal)⁻¹ ^ n < 1 := by
    rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_one]
    exact pow_lt_one₀ (by positivity) (by norm_num) pos.ne'
  exact (override_event p off needle base exceptional).trans
    (add_le_add le_rfl (search p _ (trigger_local off needle) _ small (trigger_mass off needle)))

end
end FormalProof4FHE.HasteBoots.WhirSearchWork

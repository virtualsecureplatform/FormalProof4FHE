module
public import FormalProof4FHE.HasteBoots.WhirScaledSelection

@[expose] public section
/-! Turn command budgets into explicit counts of guarded cases.
Repeated outputs, duplicate indices and wrapper choices need no extra charge. -/
namespace FormalProof4FHE.HasteBoots.WhirScaledPool
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case)
open WhirScaledSelection (fee fits scaled)
open WhirScaledPrice (units slope)
open scoped Classical
noncomputable section

def capacity (q : ℕ) (mode : Bool) := 2^58 / units q mode

theorem criterion (k q : ℕ) (mode : Bool) :
    k ≤ capacity q mode ↔ k * units q mode ≤ 2^58 :=
  Nat.le_div_iff_mul_le (by unfold units; positivity)

theorem counts :
    (capacity (2^32) false,capacity (2^32) true) = (22218,22799) ∧
    (capacity (2^36) false,capacity (2^36) true) = (1388,1425) ∧
    (capacity (2^40) false,capacity (2^40) true) = (86,89) ∧
    (capacity (2^41) false,capacity (2^41) true) = (43,44) ∧
    (capacity (2^42) false,capacity (2^42) true) = (21,22) ∧
    (capacity (2^43) false,capacity (2^43) true) = (10,11) ∧
    (capacity (2^44) false,capacity (2^44) true) = (5,5) ∧
    (capacity (2^45) false,capacity (2^45) true) = (2,2) ∧
    (capacity (2^46) false,capacity (2^46) true) = (1,1) := by decide +kernel

def eligible (q : ℕ) (mode : Bool) (c : Case) :=
  c.budget ≤ q ∧ c.n ≤ 2^64 ∧ (mode = true → c.pow18 = true)

theorem each {q : ℕ} {mode : Bool} {c : Case} (h : eligible q mode c) :
    fee c ≤ units q mode := by
  refine (scaled c h.1 h.2.1).trans ?_
  have le : slope c.pow18 ≤ slope mode := by
    cases mode with
    | false => cases c.pow18 <;> decide
    | true => rw [h.2.2 rfl]
  unfold units
  gcongr

theorem pooled (pool : Finset Case) (q : ℕ) (mode : Bool)
    (ok : ∀ c ∈ pool, eligible q mode c) (size : pool.card ≤ capacity q mode) :
    fits pool := by
  refine (Finset.sum_le_sum fun c m => each (ok c m)).trans ?_
  rw [Finset.sum_const,smul_eq_mul]
  exact (criterion _ _ _).mp size

theorem combined (pool : Finset Case) (ok : ∀ c ∈ pool, c.n ≤ 2^64)
    (limit : ((∑ c ∈ pool, c.budget) + pool.card * 2) * 3020 +
      pool.card * (7 * 2^28) ≤ 2^58) : fits pool := by
  have h (c : Case) (m : c ∈ pool) : fee c ≤ units c.budget false :=
    each ⟨le_rfl,ok c m,by simp⟩
  refine (Finset.sum_le_sum h).trans ?_
  unfold units
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.sum_mul,
    Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul]
  exact limit

theorem family_cost {k q : ℕ} {mode : Bool} (cases : Fin k → Case)
    (ok : ∀ i, eligible q mode (cases i)) :
    ∑ c ∈ Finset.univ.image cases, fee c ≤ k * units q mode := by
  have price (c : Case) (m : c ∈ Finset.univ.image cases) : fee c ≤ units q mode := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact each (ok i)
  refine (Finset.sum_le_sum price).trans ?_
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans (by simp))

theorem family {k q : ℕ} {mode : Bool} (cases : Fin k → Case)
    (ok : ∀ i, eligible q mode (cases i)) (size : k ≤ capacity q mode) :
    fits (Finset.univ.image cases) :=
  (family_cost cases ok).trans ((criterion _ _ _).mp size)

end
end FormalProof4FHE.HasteBoots.WhirScaledPool

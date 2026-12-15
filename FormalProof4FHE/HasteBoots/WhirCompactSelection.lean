module
public import FormalProof4FHE.HasteBoots.WhirSelectionDensity

@[expose] public section
/-! An adaptive budget for the guarded verifier. The same finite
pool covers either witness mode, including mixed grinding settings. -/
namespace FormalProof4FHE.HasteBoots.WhirCompactSelection
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case)
open WhirUnrestricted (Logs worst)
open WhirAuxFinish (cell)
open WhirGuardPrice (units)
open WhirSelectionDensity (hits coords)
open scoped Classical
noncomputable section

def small (c : Case) := c.budget ≤ 2^41 ∧ c.budget * c.n ≤ 2^134

/-- One unit is 2^-92. A large case retains the previous 2^-80 budget.
Impossible ledger sizes cannot pass the internal checks. -/
def charge (c : Case) : ℕ :=
  if c.budget ≤ 2^46 ∧ c.budget * c.n ≤ 2^140 then
    if small c then units c.pow18 else 4096
  else 0

def event (c : Case) := (c.withMode true).missed

theorem one (c : Case) : law (event c) ≤ (charge c : ENNReal) / 2^92 := by
  let _ := c.nz
  apply WhirJointWitness.risk_at c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc
  intro hq hn hl hr
  rw [charge,ite_eq_left (And.intro hq hn)]
  split
  next h => exact WhirGuardPrice.weighted c.pow18 h.1 h.2 hl hr
  · refine (WhirGuardPrice.wide c.pow18 hq hn hl hr).trans ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num

theorem both (c : Case) (b : Bool) : (c.withMode b).missed ⊆ event c :=
  c.mode_subset b

variable (pool : Finset Case)

theorem total :
    law (⋃ c ∈ pool, event c) ≤ ((∑ c ∈ pool, charge c : ℕ) : ENNReal) / 2^92 := by
  refine (measure_biUnion_finset_le pool event).trans ((Finset.sum_le_sum
    (fun c _ => one c)).trans ?_)
  simp only [div_eq_mul_inv,← Finset.sum_mul,Nat.cast_sum]
  exact le_rfl

def fits := (∑ c ∈ pool, charge c) ≤ 4096

theorem bound (ok : fits pool) : law (⋃ c ∈ pool, event c) ≤ 1 / 2^80 := by
  refine (total pool).trans ((ENNReal.div_le_div_right
    (Nat.cast_le.mpr (show (∑ c ∈ pool, charge c) ≤ 4096 from ok)) _).trans ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

/-- The selector and the decision to request the chain can both use the
entire world. All verifier inputs except the final mode come from the pool. -/
theorem adaptive (ok : fits pool) (pick : World → Case) (inside : ∀ w, pick w ∈ pool) :
    law {w | ∃ b, ¬ ((pick w).withMode b).Certified w} ≤ 1 / 2^80 := by
  refine le_trans (measure_mono ?_) (bound pool ok)
  rintro w ⟨b,bad⟩
  refine Set.mem_iUnion₂.mpr ⟨_,inside w,both (pick w) b ?_⟩
  by_contra good
  exact bad (Case.valid _ _ good)

/-- A single pool can also cover infinitely many cases. Logs may differ,
provided every failed assignment implies some pool failure. -/
def covers (s : Set Case) :=
  ∀ c ∈ s, ∀ r ∈ c.residual, ∃ d ∈ pool, ∃ t ∈ (d.withMode true).residual,
    cell r ⊆ cell t

theorem covered (ok : fits pool) {s : Set Case} (support : covers pool s) :
    law (worst s) ≤ 1 / 2^80 := by
  refine le_trans (measure_mono ?_) (bound pool ok)
  intro w h
  obtain ⟨c,hc,miss⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨r,hr,hit⟩ := c.cover w miss
  obtain ⟨d,hd,t,ht,sub⟩ := support c hc r hr
  exact Set.mem_iUnion₂.mpr ⟨d,hd,
    (WhirSelectionBias.covered_iff _ _).mpr ⟨t,ht,sub hit⟩⟩

theorem union (ok : fits pool) : law (worst ↑pool) ≤ 1 / 2^80 := by
  refine le_trans (measure_mono ?_) (bound pool ok)
  intro w h
  obtain ⟨c,hc,miss⟩ := Set.mem_iUnion₂.mp h
  exact Set.mem_iUnion₂.mpr ⟨c,hc,both c c.joint miss⟩

/-- Discharge the unrestricted counting criterion for every finite
collection of failure logs drawn from a fitting pool. -/
theorem density (ok : fits pool) (t : Finset (Logs ↑pool)) :
    (hits t).card * 2^80 ≤ 256^(coords t).card :=
  (WhirSelectionDensity.exact_test ↑pool 80).mp
    ((WhirUnrestricted.criterion _ _ _).mpr (union pool ok)) t

theorem charge_small (c : Case) (h : small c) : charge c = units c.pow18 := by
  have wide : c.budget ≤ 2^46 ∧ c.budget * c.n ≤ 2^140 :=
    ⟨h.1.trans (by decide),h.2.trans (by decide)⟩
  rw [charge,ite_eq_left wide,ite_eq_left h]

theorem mixed (compact : ∀ c ∈ pool, small c) :
    fits pool ↔ 227 * (pool.filter fun c => c.pow18 = true).card +
      355 * (pool.filter fun c => c.pow18 ≠ true).card ≤ 4096 := by
  unfold fits
  rw [← Finset.sum_filter_add_sum_filter_not pool (fun c => c.pow18 = true) charge]
  have a : ∀ c ∈ pool.filter (fun c => c.pow18 = true), charge c = 227 := by
    intro c hc
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hc
    rw [charge_small c (compact c m),units,ite_eq_left h]
  have b : ∀ c ∈ pool.filter (fun c => c.pow18 ≠ true), charge c = 355 := by
    intro c hc
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hc
    rw [charge_small c (compact c m),units,ite_eq_right h]
  rw [Finset.sum_congr rfl a,Finset.sum_congr rfl b,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul,mul_comm _ 227,mul_comm _ 355]

end
end FormalProof4FHE.HasteBoots.WhirCompactSelection

module
public import FormalProof4FHE.HasteBoots.WhirScaledPrice
public import FormalProof4FHE.HasteBoots.WhirCompactSelection

@[expose] public section
/-! An integer test for adaptive selection. On a small ledger use
the better of the command-sensitive and original case bounds. -/
namespace FormalProof4FHE.HasteBoots.WhirScaledSelection
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case)
open WhirCompactSelection (event charge)
open WhirScaledPrice (units slope)
open scoped Classical
noncomputable section

def fee (c : Case) :=
  if c.n ≤ 2^64 then min (charge c * 2^46) (units c.budget c.pow18)
  else charge c * 2^46

theorem old (c : Case) : fee c ≤ charge c * 2^46 := by
  unfold fee
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem scaled (c : Case) {q : ℕ} (hq : c.budget ≤ q) (hn : c.n ≤ 2^64) :
    fee c ≤ units q c.pow18 := by
  rw [fee,ite_eq_left hn]
  refine (min_le_right _ _).trans ?_
  unfold units
  gcongr

theorem one (c : Case) : law (event c) ≤ (fee c : ENNReal) / 2^138 := by
  have fallback : law (event c) ≤ ((charge c * 2^46 : ℕ) : ENNReal) / 2^138 := by
    refine (WhirCompactSelection.one c).trans_eq ?_
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show 138 = 92 + 46 by decide,pow_add,
      ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)]
  unfold fee
  split
  next hn =>
    rcases le_total (charge c * 2^46) (units c.budget c.pow18) with h|h
    · rw [min_eq_left h]
      exact fallback
    rw [min_eq_right h]
    let _ := c.nz
    apply WhirJointWitness.risk_at c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc
    exact fun hq _ hl hr => WhirScaledPrice.price c.pow18 hq hn hl hr
  · exact fallback

def fits (pool : Finset Case) := ∑ c ∈ pool, fee c ≤ 2^58

theorem previous {pool : Finset Case} (ok : WhirCompactSelection.fits pool) : fits pool := by
  refine (Finset.sum_le_sum (s := pool) (fun c _ => old c)).trans ?_
  rw [← Finset.sum_mul]
  exact (Nat.mul_le_mul_right _ ok).trans (by decide)

theorem total (pool : Finset Case) :
    law (⋃ c ∈ pool, event c) ≤ ((∑ c ∈ pool, fee c : ℕ) : ENNReal) / 2^138 := by
  refine (measure_biUnion_finset_le pool event).trans ((Finset.sum_le_sum
    (fun c _ => one c)).trans ?_)
  simp only [div_eq_mul_inv,← Finset.sum_mul,Nat.cast_sum]
  exact le_rfl

theorem bound {pool : Finset Case} (ok : fits pool) :
    law (⋃ c ∈ pool, event c) ≤ 1 / 2^80 := by
  refine (total pool).trans ((ENNReal.div_le_div_right
    (Nat.cast_le.mpr (show (∑ c ∈ pool, fee c) ≤ 2^58 from ok)) _).trans ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

theorem adaptive {pool : Finset Case} (ok : fits pool) (pick : World → Case)
    (inside : ∀ w, pick w ∈ pool) :
    law {w | ∃ b, ¬ ((pick w).withMode b).Certified w} ≤ 1 / 2^80 := by
  refine (measure_mono ?_).trans (bound ok)
  rintro w ⟨b,bad⟩
  refine Set.mem_iUnion₂.mpr ⟨_,inside w,WhirCompactSelection.both (pick w) b ?_⟩
  by_contra good
  exact bad (Case.valid _ _ good)

end
end FormalProof4FHE.HasteBoots.WhirScaledSelection

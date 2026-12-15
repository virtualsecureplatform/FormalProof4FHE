module
public import FormalProof4FHE.HasteBoots.WhirNonceBill
public import FormalProof4FHE.HasteBoots.WhirRoundTail

@[expose] public section
/-! Pay for arbitrarily late winners from the slack left by compact
charges. Only a short initial segment needs a verifier log check. -/
namespace FormalProof4FHE.HasteBoots.WhirNonceWindow
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case)
open WhirJointQueries (Seed)
open WhirPreludeCases (logs)
open WhirPowRetries (cycle)
open WhirNonceSelector (step)
open WhirNonceOverlap (safe eligible earlier bill)
open WhirReplayPool (pool units)
open WhirForcedLifetime (uncertified)
open WhirCompactSelection (charge small)
open scoped Classical
noncomputable section

variable (b : ℕ) (s : Seed) (pick : ℕ → Case) (q : ℕ) (mode : Bool)

def checks := ∀ i < q, ∀ r ∈ logs ((pick i).withMode true).verifier,
  safe b (cycle s) r i ∧ (WhirNonceBill.prior b s r i).card ≤ if mode then 17 else 10

theorem amount (fit : q ≤ 2^64)
    (size : ∀ i < q, small (pick i) ∧ (pick i).pow18 = mode)
    (ok : checks b s pick q mode) (w : World) :
    units (step b (cycle s) pick) (.inl 0) q w ≤ 4086 := by
  let a := eligible b (cycle s) pick q w
  have index (i : ℕ) (m : i ∈ a) : i < q := Finset.mem_range.mp (Finset.mem_filter.mp m).1
  unfold units
  rw [← Nat.cast_sum]
  suffices ∑ c ∈ pool (step b (cycle s) pick) (.inl 0) q w, charge c ≤ 4086 by
    exact_mod_cast this
  by_cases ne : a.Nonempty
  · obtain ⟨i,m,r,hr,sub⟩ := WhirNonceOverlap.cover b (cycle s) pick q w
      (fun j h t ht => (ok j (index j h) t ht).1) ne
    have num := (ok i (index i m) r hr).2
    rw [WhirNonceBill.exact b s r ((index i m).trans_le fit)] at num
    exact (Finset.sum_le_sum_of_subset sub).trans
      (WhirNonceOverlap.compact_bill b (cycle s) pick mode size (index i m) r num)
  · have empty : pool (step b (cycle s) pick) (.inl 0) q w = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro c hc
      obtain ⟨r,hr,out⟩ := (WhirReplayPool.member _ _ _ _ _).mp hc
      obtain ⟨i,hi,eq,h⟩ := (WhirNonceSelector.selected b _ pick q _ c).mp out
      subst c
      exact ne ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,r,hr,h⟩⟩
    simp [empty]

theorem bound (grind : b = 17 ∨ b = 18) (fit : q ≤ 2^64)
    (size : ∀ i < q, small (pick i) ∧ (pick i).pow18 = mode)
    (ok : checks b s pick q mode) :
    law (uncertified (step b (cycle s) pick) (.inl 0)) ≤
      4086 / 2^92 + WhirPowRetries.miss b ^ q := by
  refine (WhirCertificateInterval.interval _ _ q).2.trans (add_le_add ?_ ?_)
  · refine (WhirPrefixCharge.replay_bound _ _ q).trans (ENNReal.div_le_div_right ?_ _)
    refine (lintegral_mono (amount b s pick q mode fit size ok)).trans ?_
    simp
  · rw [← WhirCertificateInterval.pending_mass,WhirNonceSelector.pending,
      WhirPowRetries.before_wrap b grind s q fit]

def limit (b : ℕ) := 2^b * 62

theorem risk (grind : b = 17 ∨ b = 18)
    (size : ∀ i < limit b, small (pick i) ∧ (pick i).pow18 = mode)
    (ok : checks b s pick (limit b) mode) :
    law (uncertified (step b (cycle s) pick) (.inl 0)) ≤ 1 / 2^80 := by
  have fit : limit b ≤ 2^64 := by rcases grind with rfl|rfl <;> decide
  refine (bound b s pick (limit b) mode grind fit size ok).trans ?_
  rw [limit,pow_mul]
  refine (add_le_add le_rfl (pow_le_pow_left₀ zero_le (WhirRoundTail.batch b grind) 62)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  have size' : (4086 : ℚ) / 2^92 + (1000 / 2718)^62 ≤ 1 / 2^80 := by decide +kernel
  have calc' := (Rat.cast_le (K := ℝ)).mpr size'
  push_cast at calc'
  simpa using calc'

end
end FormalProof4FHE.HasteBoots.WhirNonceWindow

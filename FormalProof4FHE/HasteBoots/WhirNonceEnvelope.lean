module
public import FormalProof4FHE.HasteBoots.WhirVerifierKeys

@[expose] public section
/-! A bound on first-hit probabilities that holds for every seed and every
trace with a bounded number of distinct keys, including traces that already reveal the winner. -/
namespace FormalProof4FHE.HasteBoots.WhirNonceEnvelope
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Trace Case seen)
open WhirPreludeCases (logs tape)
open WhirSharedMachine (shared)
open WhirJointQueries (Seed)
open WhirNonceSparse (score touched)
open WhirPowRetries (miss)
open WhirMerkleCache (keys)
open scoped Classical
noncomputable section

theorem length (c : Case) (r : Trace) (hr : r ∈ logs (c.withMode true).verifier) :
    r.length ≤ 2 * c.budget := by
  let _ := c.nz
  have eq := (Finset.mem_filter.mp hr).2.1
  rw [← eq]
  change (OracleProgram.run (WhirJointWitness.verifier c.l c.z c.pow18 c.d c.budget c.fuel
    c.attempts c.mode c.reg c.ctx c.left c.right c.x c.y c.lc c.rc) (shared (tape r))).run.2.length ≤ _
  unfold WhirJointWitness.verifier
  by_cases ok : WhirGuardedWitness.check c.l c.z c.budget c.n = true
  · rw [ite_eq_left ok]
    have h := WhirScopedReplay.observations_eq c.l c.z c.pow18 c.d c.budget c.fuel
      c.attempts c.mode c.reg c.ctx c.left c.right c.x c.y c.lc c.rc
    unfold WhirScopedReplay.observations at h
    exact WhirDigestClosure.calls _ _ _ _ h _
  · rw [ite_eq_right ok]
    exact Nat.zero_le _

theorem count (b : ℕ) (s : Seed) (r : Trace) (i : ℕ) :
    (touched b s r i).card ≤ (keys r).toFinset.card := by
  have sub : (seen r).image WhirInputSwitch.key ⊆ (keys r).toFinset := by
    intro x m
    obtain ⟨y,h,rfl⟩ := Finset.mem_image.mp m
    exact List.mem_toFinset.mpr (WhirInputSwitch.observed r y h)
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans
    (Finset.card_le_card sub))

def weight (m i : ℕ) := miss 18 ^ (i - m)

theorem point (b : ℕ) (grind : b = 17 ∨ b = 18) (s : Seed) (r : Trace)
    (i m : ℕ) (size : (keys r).toFinset.card ≤ m) : score b s r i ≤ weight m i := by
  have le : WhirNoncePosterior.chance b s r i ≤ 1 := by
    unfold WhirNoncePosterior.chance
    split
    · exact zero_le
    rw [← WhirSelectionBits.box_mass]
    exact prob_le_one
  have mono : miss b ≤ miss 18 := by
    rcases grind with rfl|rfl
    · exact tsub_le_tsub_left (ENNReal.div_le_div_left (by norm_num) _) _
    · exact le_rfl
  unfold score WhirNonceSparse.survival weight
  refine (mul_le_of_le_one_right zero_le le).trans ?_
  refine (mul_le_of_le_one_right zero_le (Finset.prod_le_one (fun _ _ => tsub_le_self))).trans ?_
  exact (pow_le_pow_left₀ zero_le mono _).trans
    (pow_le_pow_of_le_one zero_le tsub_le_self
      (Nat.sub_le_sub_left ((count b s r i).trans size) i))

theorem geometric (n : ℕ) :
    (∑ j ∈ Finset.range n, miss 18 ^ j) + miss 18 ^ n * 2^18 = (2 : ENNReal)^18 := by
  have step : 1 + miss 18 * 2^18 = 2^18 := by
    have h := congrArg (fun x : ENNReal => x * 2^18)
      (add_tsub_cancel_of_le (WhirSearchWork.small_rate 18 (.inr rfl)).le)
    rw [add_mul,ENNReal.div_mul_cancel (by positivity) (by finiteness),one_mul] at h
    exact h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ,add_assoc,mul_assoc,← mul_one_add,step]
    exact ih

theorem total (m n : ℕ) : ∑ i ∈ Finset.range n, weight m i ≤ (m : ENNReal) + 2^18 := by
  refine (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left n m))).trans ?_
  rw [Finset.sum_range_add]
  have init : ∑ i ∈ Finset.range m, weight m i = (m : ENNReal) := by
    rw [Finset.sum_congr rfl (fun i hi => show weight m i = 1 by
      rw [weight,Nat.sub_eq_zero_of_le (Finset.mem_range.mp hi).le,pow_zero])]
    simp
  rw [init]
  simp only [weight,Nat.add_sub_cancel_left]
  exact add_le_add le_rfl (le_trans le_self_add (geometric n).le)

theorem term (a : WhirAdaptiveNonce.Plan) (l : Trace) (i m : ℕ)
    (size : l.length + (a.pick i).budget ≤ m) :
    WhirNonceJoin.term a.bits a.seed l (a.pick i) i ≤
      weight m i * law (WhirAuxFinish.cell l ∩ WhirCompactSelection.event (a.pick i)) := by
  rw [WhirCertificateInterval.branch,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  apply mul_le_mul_left
  apply point _ (WhirAdaptiveNonce.grind a)
  rw [WhirVerifierKeys.append,List.toFinset_append]
  have left : (keys l).toFinset.card ≤ l.length :=
    (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
  have right := WhirVerifierKeys.distinct (a.pick i) r (Finset.mem_filter.mp hr).1
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add left right).trans size)

end
end FormalProof4FHE.HasteBoots.WhirNonceEnvelope

module
public import FormalProof4FHE.HasteBoots.WhirPreludeReview
public import FormalProof4FHE.HasteBoots.WhirPreludeJoint

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirReviewBudget
open InputIndexedOracle NativeTranscript ObservationReplay
open WhirSharedMachine (view)
open WhirPreludeReview (failures failures_eq)
open WhirPreludeObserved (loss)
noncomputable section

abbrev Logs := Finset (List Observation)

def size (l : List Observation) := (footprint (l.map view)).card
def width (ls : Logs) := ls.sup size

/-- Scale each cylinder to the largest byte footprint, without rounding. -/
def count (ls : Logs) : ℕ := ∑ l ∈ ls, 256 ^ (width ls - size l)

def mass (ls : Logs) := ∑ l ∈ ls, (256 : ENNReal)⁻¹ ^ size l

theorem scale (ls : Logs) : mass ls * 256 ^ width ls = (count ls : ENNReal) := by
  unfold mass count
  rw [Finset.sum_mul,Nat.cast_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have le : size l ≤ width ls := Finset.le_sup hl
  rw [Nat.cast_pow,Nat.cast_ofNat,← ENNReal.inv_pow]
  nth_rw 1 [← Nat.add_sub_of_le le]
  rw [pow_add,← mul_assoc,ENNReal.inv_mul_cancel (by positivity) (by finiteness),one_mul]

/-- Exact comparison using two natural numbers, even for the empty set. -/
def fits (ls : Logs) (units bits : ℕ) : Bool :=
  decide (count ls * 2^bits ≤ 256 ^ width ls * units)

theorem fits_iff (ls : Logs) (units bits : ℕ) :
    fits ls units bits = true ↔ mass ls ≤ units / 2^bits := by
  have eq : mass ls = (count ls : ENNReal) / 256 ^ width ls := by
    rw [ENNReal.eq_div_iff (by positivity) (by finiteness)]
    exact (mul_comm _ _).trans (scale ls)
  rw [fits,decide_eq_true_eq,eq,ENNReal.div_le_iff (by positivity) (by finiteness),
    mul_comm (units / 2^bits : ENNReal),← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
  norm_cast

open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Prelude)
open WhirAuxFork (Parent)
open WhirLiftTerminal (jobs)
open WhirLiftFreeze (Source)
open WhirTerminalMachine (design)
open WhirGkrCircuit (registered)
open WhirMultiplicity (publicData)
open WhirCausalVerifier (Joint tail withStages)

variable {br ks : Setup} {index k n m gl gr rl rr : ℕ}
    (pow18 : Bool) (pr : Digest) [NeZero k] (q fuel attempts : ℕ)
    (mode : Prelude br ks index k)
    (stages : Parent → WhirLiftTerminal.Stage br ks n m k) (ctx : Digest)

def allowance :=
  fits (failures pr fuel attempts mode (jobs stages) q
    (publicData ctx (registered (design (jobs stages)))) (tail pow18 pr q fuel stages ctx)) q 133

theorem allowance_iff :
    allowance pow18 pr q fuel attempts mode stages ctx = true ↔
      law (loss pr fuel attempts mode (jobs stages) q
        (publicData ctx (registered (design (jobs stages)))) (tail pow18 pr q fuel stages ctx)) ≤
      (q : ENNReal) * (1 / 2^133) := by
  rw [allowance,fits_iff,failures_eq,WhirPreludeObserved.exact_mass,← mul_div_assoc,mul_one]
  rfl

/-- For this joint report alone, the reserve in withStages can pay
for accepted logs with missing evidence. Do not spend it again on stages. -/
theorem unchanged (l : Source br gl rl 18 228 19 1) (r : Source ks gr rr 18 228 19 1)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (ok : allowance pow18 pr q fuel attempts mode stages ctx = true) :
    Joint pow18 pr q fuel attempts mode stages ctx l r (1 / 2^81) := by
  obtain ⟨e,sz,good⟩ := WhirPreludeJoint.unchanged pow18 pr q fuel attempts mode stages ctx l r hq
  have le := (allowance_iff pow18 pr q fuel attempts mode stages ctx).mp ok
  exact ⟨e,sz.trans ((add_le_add le_rfl le).trans
    (withStages q _ (by cases pow18 <;> decide) hq hn hl hr)),good⟩

theorem guarded (l : Source br gl rl 18 228 19 1) (r : Source ks gr rr 18 228 19 1)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    Joint pow18 pr q fuel attempts (WhirPreludeReview.checked pr fuel attempts mode (jobs stages))
      stages ctx l r (1 / 2^81) := by
  rw [WhirPreludeReview.same]
  exact WhirPreludeJoint.guardedBound pow18 pr q fuel attempts mode stages ctx l r hq hn hl hr

end
end FormalProof4FHE.HasteBoots.WhirReviewBudget

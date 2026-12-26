module
public import FormalProof4FHE.HasteBoots.WhirPooledJoint

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledLegacy
open InputIndexedOracle MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirDynamicScript (Salt Bank Slot Op Reply issued bytes invalid bit)
open WhirDynamicGame (Entry Registry Realization Game advance decideReply)
open WhirDynamicLocal (packet decoder outage)
open WhirDynamicBinding (matchesPair)
open WhirDynamicCharge (price fault)
open WhirDynamicTrace (debit Failure)
open WhirHonestAdaptivePlan (value cost)
open WhirMultiFeedback (check)
open WhirMultiInteraction (view)
open WhirMultiObserve (Seen branch)
open WhirMultiComplete (Job)
open WhirMultiRegistration (Public)
open WhirHonestStreamEightyPublic (correct)
open OracleProgram (Program)
open WhirPooledLedger (bill alert fee problem admission)
open WhirPooledAverage (mean unitCost unitRate)
open WhirMultiRead (Tape)
open WhirDynamicScript (Plan)
open scoped Classical
noncomputable section

open WhirDynamicSecurity (experiment realize)
open WhirPooledJoint (risk pooled)

variable (t : Trusted) (c : Context) {n : ℕ} (z : Realization n)

theorem overhead (u : Slot) (e : Entry) (op : Op) :
    admission e op ≤ price t c u e op := by
  cases e <;> cases op <;> simp [admission,price]

theorem twice {g : Game n} {d : Registry n} {b : Fin n → ℕ}
    (h : Failure t c z g d b) (W : ℕ) (budget : 2 * (∑ i, b i) ≤ W) :
    ∃ i, alert t c z i g d W := by
  induction h generalizing W with
  | @here i op f d bad =>
    have le := overhead t c (z i) (d i) op
    rw [WhirDynamicTrace.total] at budget
    refine ⟨i,?_,Or.inl ⟨rfl,WhirPooledLedger.includeFault _ _ _ _ _ bad⟩⟩
    unfold fee
    omega
  | @later i op f d b _ ih =>
    have le := overhead t c (z i) (d i) op
    rw [WhirDynamicTrace.total] at budget
    obtain ⟨l,hit⟩ := ih (W-fee t c (z i) (d i) op) (by unfold fee; omega)
    exact ⟨l,by unfold fee; omega,Or.inr hit⟩

variable {k : ℕ} (code : Fin n ↪ (Fin k → Byte)) (salt : Salt ↪ (Fin 32 → Byte))

/-- The old price can pay for at most min(n,W) first registrations. -/
theorem bounded (g : Game n) (W : ℕ) (hi : W + min n W ≤ 2^48) :
    experiment n {x | ∃ b, Failure t c (realize code salt x) g (fun _ => none) b ∧
      ∑ i, b i ≤ W} ≤ risk (W + min n W) := by
  by_cases small : n ≤ W
  · rw [min_eq_left small] at hi ⊢
    exact WhirPooledJoint.legacy t c g code salt W hi
  · rw [min_eq_right (le_of_not_ge small)] at hi ⊢
    refine (measure_mono ?_).trans (pooled t c g code salt _ hi)
    rintro x ⟨b,h,le⟩
    exact twice t c _ h _ (by omega)

end
end FormalProof4FHE.HasteBoots.WhirPooledLegacy

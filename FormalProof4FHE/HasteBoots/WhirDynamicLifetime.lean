module
public import FormalProof4FHE.HasteBoots.WhirDynamicSecurity

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDynamicLifetime
open MeasureTheory InputIndexedOracle
open WhirMultiRead (Tape)
open WhirMultiObserve (Seen branch)
open WhirMultiRegistration (Public install)
open WhirMultiNative (good verifier)
open WhirMultiComplete (Job loss)
open WhirMultiHonest (Choice)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirHonestAdaptivePlan (cost value)
open WhirMultiInteraction (Strategy succeeds view)
open WhirMultiService (work)
open OracleProgram (Program)
open scoped Classical
noncomputable section
open WhirDynamicLocal (publish outage decoder packet Packet)
open WhirDynamicScript
open WhirMultiInteraction (Budget)
open WhirMultiFeedback (check)
open WhirHonestStreamEightyPublic (correct)
open WhirDynamicGame
open WhirDynamicBinding (matchesPair delivered)
open WhirDynamicCharge (price fault alarm immediate propagate)
open WhirDynamicFiber (iid)
open WhirDynamicJoint (reserve event joint)

open WhirDynamicTrace (debit Failure)
open WhirDynamicSecurity (experiment realize adaptive)
open WhirHonestNativeMaskProtocol (send)

variable (t : Trusted) (c : Context) (u : Slot)

/-- The actual native sender can produce a request for the registered
pair which gets a positive answer whenever this decoder is revisited. -/
def serves (j : Job) (plan : Plan) :=
  let p := publish t c j (u.2 u.1).1
  let w := (u.2 u.1).2
  let a := plan u.1 (packet t c j (u.2 u.1).1)
  let d := value a w
  cost a w ≤ 2^46 →
    ∃ h : good t j.x j.y p, WhirMultiSchedule.prepared t c j p w h ∧
    ∃ q, send t j.x j.y p.2.2.1 p.2.2.2
      c j.mem j.first j.second j.m j.tail j.u h d.roots d.cursor d.vec w = some q ∧
      matchesPair t j q ∧ decideReply t c u (some (j,u.1,p)) (.submit q) = bit true

def valid : Entry → Op → Prop
  | none, .register j plan => serves t c u j plan
  | some (j,s,p), .submit q =>
    decideReply t c u (some (j,s,p)) (.submit q) = bit true →
      matchesPair t j q ∧ correct q.table
  | _, _ => True

theorem step (e : Entry) (op : Op) (ok : ¬ fault t c u e op) : valid t c u e op := by
  rcases e with _|⟨j,s,p⟩ <;> cases op <;> simp only [fault] at ok <;> simp only [valid]
  · intro small
    have yes := Classical.byContradiction (fun no => ok ⟨small,no⟩)
    obtain ⟨h,pre,q,out,pair,accept⟩ := yes
    refine ⟨h,pre,q,out,pair,?_⟩
    rw [decideReply,ite_eq_left pair]
    exact congrArg bit ((WhirMultiFeedback.response _ _ _ _).mpr accept)
  · exact fun h => Classical.byContradiction fun no => ok ⟨h,no⟩

variable {n k : ℕ} (z : Realization n)

/-- Every paid step is checked, then the same history continues with a
smaller ledger. The guarantee ends before the first over-budget command. -/
def protectedRun : Game n → Registry n → (Fin n → ℕ) → Prop
  | .stop, _, _ => True
  | .step i op f, d, limit =>
    let k := price t c (z i) (d i) op
    let r := decideReply t c (z i) (d i) op
    k ≤ limit i → valid t c (z i) (d i) op ∧
      protectedRun (f r) (Function.update d i (advance (d i) op r))
        (Function.update limit i (limit i - k))

theorem prefixSafe (g : Game n) (d : Registry n) (limit : Fin n → ℕ)
    (clear : ∀ bill ≤ limit, ¬ Failure t c z g d bill) :
    protectedRun t c z g d limit := by
  induction g generalizing d limit with
  | stop => trivial
  | step i op f ih =>
    intro paid
    constructor
    · apply step
      intro hit
      refine clear _ ?_ (.here hit)
      intro l
      by_cases h : i = l
      · subst l; simpa [debit] using paid
      · simp [debit,h]
    · apply ih
      intro bill le hit
      refine clear _ ?_ (.later hit)
      intro l
      have h := le l
      by_cases eq : i = l
      · subst l
        simp only [Function.update_self] at h
        simp only [debit,ite_true]
        omega
      · simp only [Function.update_of_ne (Ne.symm eq)] at h
        simpa only [debit,ite_eq_right eq] using h

theorem security (slot : Fin n ↪ (Fin k → Byte)) (salt : Salt ↪ (Fin 32 → Byte))
    (g : Game n) (limit : Fin n → ℕ) (W : ℕ) (budget : reserve limit ≤ W) :
    experiment n {x | ¬ protectedRun t c (realize slot salt x) g (fun _ => none) limit} ≤
      (W : ENNReal) / 2^128 := by
  refine (measure_mono ?_).trans (adaptive slot salt t c g limit W budget)
  intro x bad
  by_contra clear
  exact bad (prefixSafe t c _ _ _ _ fun bill le hit => clear ⟨bill,hit,le⟩)

end
end FormalProof4FHE.HasteBoots.WhirDynamicLifetime

module
public import FormalProof4FHE.HasteBoots.WhirDynamicGame

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDynamicCharge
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

variable (t : Trusted) (c : Context) (u : Slot)

/-- A command costs one unit plus every oracle command it invokes.
Setup preprocessing is covered by a separate probability allowance. -/
def price : Entry → Op → ℕ
  | _, .query r tag p => cost p (view (u.2 r) tag) + 1
  | some (j,s,p), .submit a =>
    let v := decoder t c j p
    if matchesPair t j a then cost (check v.profile v.parse a) (u.2 s).2 + 1 else 1
  | _, _ => 1

/-- Registration promises honest delivery on this same tape. The condition
on the selector is the prior-query limit of the native completeness theorem. -/
def fault : Entry → Op → Prop
  | none, .register j plan =>
    let p := publish t c j (u.2 u.1).1
    let a := plan u.1 (packet t c j (u.2 u.1).1)
    cost a (u.2 u.1).2 ≤ 2^46 ∧ ¬ delivered t j c p a (u.2 u.1).2
  | some (j,s,p), .submit a =>
    decideReply t c u (some (j,s,p)) (.submit a) = bit true ∧
      ¬ (matchesPair t j a ∧ correct a.table)
  | _, _ => False

def alarm : Entry → Script → ℕ → Prop
  | none, a, b => ∀ W k, b ≤ W → b ≤ k → before t c u W a k
  | some (j,s,p), a, b => ∀ B : Budget, (∀ q v n, q + v + n ≤ b → B q v n) →
      after s u.2 (decoder t c j p) a B

variable (e : Entry) (op : Op) (f : Reply → Script)

theorem immediate (h : fault t c u e op) :
    alarm t c u e (emit t e op f) (price t c u e op) := by
  rcases e with _|⟨j,s,p⟩ <;> cases op <;> simp only [fault] at h
  · intro W k _ _
    apply Or.inl
    by_contra ok
    exact h.2 (WhirDynamicBinding.honest _ _ _ _ _ _ h.1 ok)
  · rename_i a
    by_cases ok : matchesPair t j a
    · simp only [decideReply,ite_eq_left ok,bit,Sum.inr.injEq,Sum.inl.injEq] at h
      intro B paid
      have bad : ¬ correct a.table := fun yes => h.2 ⟨ok,yes⟩
      simp only [emit,ite_eq_left ok,after,h.1,bad,not_false_eq_true,and_self,ite_true]
      apply paid
      simp [price,ok]
    · simp [decideReply,ok,bit] at h

theorem propagate (b : ℕ)
    (h : let r := decideReply t c u e op
         alarm t c u (advance e op r) (f r) b) :
    alarm t c u e (emit t e op f) (price t c u e op + b) := by
  rcases e with _|⟨j,s,p⟩
  · intro W k w l
    cases op with
    | query r tag p =>
      simp only [price] at w l
      exact ⟨by omega,.inr (h W (k-1) (by omega) (by omega))⟩
    | submit => exact h W k ((Nat.le_add_left _ _).trans w) ((Nat.le_add_left _ _).trans l)
    | register j plan =>
      exact Or.inr (h (work W) fun _ _ _ le => le.trans ((Nat.le_add_left _ _).trans w))
  · intro B paid
    cases op with
    | register => exact h B fun q v n le => paid q v n (le.trans (Nat.le_add_left _ _))
    | query r tag p =>
      simp only [emit,after]
      apply h
      intro q v n le
      split <;> apply paid <;> simp only [price] <;> omega
    | submit a =>
      by_cases ok : matchesPair t j a
      · simp only [decideReply,ite_eq_left ok,advance] at h
        simp only [emit,ite_eq_left ok,after]
        split
        · apply paid
          simp [price,ok]
        · apply h
          intro q v n le
          apply paid
          simp only [price,ite_eq_left ok]
          omega
      · simp only [decideReply,ite_eq_right ok,advance] at h
        simp only [emit,ite_eq_right ok]
        exact h B fun q v n le => paid q v n (le.trans (Nat.le_add_left _ _))

end
end FormalProof4FHE.HasteBoots.WhirDynamicCharge

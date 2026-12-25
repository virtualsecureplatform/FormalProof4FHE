module
public import FormalProof4FHE.HasteBoots.WhirDynamicLifetime

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledLedger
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
open scoped Classical
noncomputable section

variable (t : Trusted) (c : Context)

/-- Exactly one extra unit for issuing a new registration. -/
def admission : Entry → Op → ℕ
  | none, .register _ _ => 1
  | _, _ => 0

def fee (u : Slot) (e : Entry) (op : Op) := price t c u e op + admission e op

theorem positive (u : Slot) (e : Entry) (op : Op) : 0 < fee t c u e op := by
  apply Nat.add_pos_left
  rcases e with _|⟨j,s,p⟩ <;> cases op <;> simp [price]
  split <;> omega

def problem (u : Slot) (e : Entry) (op : Op) :=
  match e,op with
  | none, .register j plan =>
    let p := packet t c j (u.2 u.1).1
    outage t c j p.1 (plan u.1 p) (u.2 u.1).2
  | _, _ => fault t c u e op

theorem includeFault (u : Slot) (e : Entry) (op : Op) (h : fault t c u e op) :
    problem t c u e op := by
  cases e <;> cases op <;> try exact h
  by_contra no
  exact h.2 (WhirDynamicBinding.honest _ _ _ _ _ _ h.1 no)

variable {n : ℕ} (z : Realization n)

/-- When a command exhausts the pool, count only its affordable prefix. -/
def bill : Game n → Registry n → ℕ → Fin n → ℕ
  | .stop, _, _ => 0
  | .step l op f, d, W =>
    let r := decideReply t c (z l) (d l) op
    let k := fee t c (z l) (d l) op
    debit l (min W k) (bill (f r) (Function.update d l (advance (d l) op r)) (W-k))

def alert (i : Fin n) : Game n → Registry n → ℕ → Prop
  | .stop, _, _ => False
  | .step l op f, d, W =>
    let r := decideReply t c (z l) (d l) op
    let k := fee t c (z l) (d l) op
    k ≤ W ∧ ((l = i ∧ problem t c (z l) (d l) op) ∨
      alert i (f r) (Function.update d l (advance (d l) op r)) (W-k))

theorem conserved (g : Game n) (d : Registry n) (W : ℕ) :
    ∑ i, bill t c z g d W i ≤ W := by
  induction g generalizing d W with
  | stop => simp [bill]
  | step l op f ih =>
    rw [bill]
    rw [WhirDynamicTrace.total]
    refine (Nat.add_le_add_left (ih _ _ _) _).trans ?_
    omega

theorem cap (i : Fin n) (g : Game n) (d : Registry n) (W : ℕ) :
    bill t c z g d W i ≤ W :=
  (Finset.single_le_sum (f := bill t c z g d W) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans (conserved t c z g d W)

/-- The potential counts registrations still available. -/
def vacant (d : Registry n) := ∑ i, if d i = none then 1 else 0

theorem release (d : Registry n) (l : Fin n) (op : Op) :
    let r := decideReply t c (z l) (d l) op
    admission (d l) op + vacant (Function.update d l (advance (d l) op r)) = vacant d := by
  let r := decideReply t c (z l) (d l) op
  let d' := Function.update d l (advance (d l) op r)
  change admission (d l) op + vacant d' = vacant d
  rw [vacant,← WhirDynamicTrace.total l, vacant]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : l = i
  · subst i
    simp only [debit,ite_true,d',Function.update_self,r]
    cases d l <;> cases op <;> simp [admission,advance,decideReply,issued]
  · simp only [debit,ite_eq_right h,d',Function.update_of_ne (Ne.symm h)]

theorem original {g : Game n} {d : Registry n} {b : Fin n → ℕ}
    (h : Failure t c z g d b) (W : ℕ) (budget : (∑ i, b i) + vacant d ≤ W) :
    ∃ i, alert t c z i g d W := by
  induction h generalizing W with
  | @here i op f d bad =>
    have le := release t c z d i op
    rw [WhirDynamicTrace.total] at budget
    refine ⟨i,?_,Or.inl ⟨rfl,includeFault _ _ _ _ _ bad⟩⟩
    unfold fee
    dsimp only at le
    omega
  | @later i op f d b _ ih =>
    have le := release t c z d i op
    rw [WhirDynamicTrace.total] at budget
    dsimp only at le ih
    obtain ⟨l,hit⟩ := ih (W-fee t c (z i) (d i) op) (by unfold fee; omega)
    exact ⟨l,by unfold fee; omega,Or.inr hit⟩

end
end FormalProof4FHE.HasteBoots.WhirPooledLedger

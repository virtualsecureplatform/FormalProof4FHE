module
public import FormalProof4FHE.HasteBoots.WhirPooledLedger
public import FormalProof4FHE.HasteBoots.WhirPooledWitness

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledAction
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
open scoped Classical
noncomputable section

open WhirPooledMeter (count runCount)
open WhirMultiGame (label label_value label_cost)
open WhirSharedMachine (shared)
open WhirHonestStreamDesign (Request)

variable {n : ℕ}

structure Focus (n : ℕ) where
  i : Fin n
  s : Salt
  j : Job
  p : Public
  rest : Realization n
  bank : Bank
  setup : World

def Focus.world (a : Focus n) (w : World) : Realization n :=
  Function.update a.rest a.i (a.s,Function.update a.bank a.s (a.setup,w))

def Focus.entry (a : Focus n) : Entry := some (a.j,a.s,a.p)

variable (t : Trusted) (c : Context) (a : Focus n)

def charge {A : Type} (p : Program A) (f : A → Reply) :=
  label (count p 0) fun x => (f x.1,x.2+1)

theorem chargeRun {A : Type} (p : Program A) (f : A → Reply) (w : World) :
    value (charge p f) w = (f (value p w),cost p w + 1) ∧ cost (charge p f) w = cost p w := by
  rw [charge,label_value,label_cost]
  unfold value cost
  rw [runCount,zero_add]
  exact ⟨rfl,rfl⟩

def localStep : Op → Program (Reply × ℕ)
  | .query s tag p =>
    if s = a.s then
      if tag then charge p bytes else .pure (bytes (value p a.setup),cost p a.setup + 1)
    else .pure (bytes (value p (view (a.bank s) tag)),cost p (view (a.bank s) tag) + 1)
  | .submit q =>
    let v := decoder t c a.j a.p
    if matchesPair t a.j q then charge (check v.profile v.parse q) bit else .pure (bit false,1)
  | .register _ _ => .pure (invalid,1)

def action (d : Registry n) (l : Fin n) (op : Op) : Program (Reply × ℕ) :=
  if l = a.i then localStep t c a op else
    .pure (decideReply t c (a.rest l) (d l) op,fee t c (a.rest l) (d l) op)

theorem localRun (w : World) (op : Op) :
    let u := a.world w a.i
    value (localStep t c a op) w =
      (decideReply t c u a.entry op,fee t c u a.entry op) ∧
    cost (localStep t c a op) w ≤ fee t c u a.entry op := by
  cases op with
  | register => exact ⟨rfl,Nat.zero_le _⟩
  | query s tag p =>
    by_cases h : s = a.s
    · subst s
      cases tag
      · simp only [localStep,ite_true,Focus.world,Function.update_self,Focus.entry,fee,price,
          decideReply,admission,view,ite_false,Bool.false_eq_true,Nat.add_zero]
        exact ⟨rfl,Nat.zero_le _⟩
      · simp only [localStep,ite_true,Focus.world,Function.update_self,Focus.entry,fee,price,
          decideReply,admission,view,Nat.add_zero,(chargeRun p bytes w).1,(chargeRun p bytes w).2]
        exact ⟨trivial,Nat.le_succ _⟩
    · simp only [localStep,ite_eq_right h,Focus.world,Function.update_self,Function.update_of_ne h,
        Focus.entry,fee,price,decideReply,admission,Nat.add_zero]
      exact ⟨rfl,Nat.zero_le _⟩
  | submit q =>
    simp only [localStep,Focus.world,Function.update_self,Focus.entry,fee,price,decideReply,
      admission,Nat.add_zero]
    split
    · exact ⟨(chargeRun _ _ _).1,(chargeRun _ _ _).2.le.trans (Nat.le_succ _)⟩
    · exact ⟨rfl,Nat.zero_le _⟩

theorem actionRun (w : World) (d : Registry n) (l : Fin n) (op : Op) (live : d a.i = a.entry) :
    let u := a.world w l
    value (action t c a d l op) w =
      (decideReply t c u (d l) op,fee t c u (d l) op) ∧
    cost (action t c a d l op) w ≤ fee t c u (d l) op := by
  by_cases h : l = a.i
  · subst l
    simp only [action,ite_true,live]
    exact localRun t c a w op
  · simp only [action,ite_eq_right h,Focus.world,Function.update_of_ne h]
    exact ⟨rfl,Nat.zero_le _⟩

theorem persists (d : Registry n) (l : Fin n) (op : Op) (r : Reply)
    (live : d a.i = a.entry) :
    Function.update d l (advance (d l) op r) a.i = a.entry := by
  by_cases h : l = a.i
  · subst l; rw [Function.update_self,live];rfl
  · rw [Function.update_of_ne (Ne.symm h),live]

end
end FormalProof4FHE.HasteBoots.WhirPooledAction

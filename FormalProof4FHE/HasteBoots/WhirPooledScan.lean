module
public import FormalProof4FHE.HasteBoots.WhirPooledAction

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledScan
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

open WhirPooledAction (Focus action actionRun persists)
open WhirPooledWitness (Scan Covers)
open WhirHonestStreamDesign (Request)
open WhirHonestParentChecked (accepted initial)
open WhirPooledMeter (meter measured)
open WhirHonestAdaptivePlan (result charge)

variable {n : ℕ} (t : Trusted) (c : Context) (a : Focus n)
local notation "V" => decoder t c a.j a.p
local notation "R" => WhirMultiCompose.Verifier.profile V
local notation "P" => WhirMultiCompose.Verifier.parse V

def found (l : Fin n) (op : Op) (r : Reply) : Option Request :=
  match op with
  | .submit q => if l = a.i ∧ r = bit true ∧ ¬ correct q.table then some q else none
  | _ => none

def scan : Game n → Registry n → ℕ → Scan R
  | .stop, _, _ => .pure none
  | .step l op f, d, W =>
    OracleProgram.bind (meter W (action t c a d l op)) fun
      | none => .pure none
      | some ((r,k),_) =>
        if k ≤ W then
          match found a l op r with
          | some q => initial R 9 q
          | none => scan (f r) (Function.update d l (advance (d l) op r)) (W-k)
        else .pure none

variable (w : World) (d : Registry n) (l : Fin n) (op : Op)
local notation "Z" => a.world w

theorem winning (live : d a.i = a.entry) (q : Request)
    (h : found a l op (decideReply t c (Z l) (d l) op) = some q) :
    l = a.i ∧ accepted R P 9 q w ∧ ¬ correct q.table ∧
      cost (check R P q) w ≤ fee t c (Z l) (d l) op := by
  cases op <;> simp only [found] at h <;> try contradiction
  split at h
  · rename_i cond
    obtain ⟨eq,yes,bad⟩ := cond
    subst l
    cases h
    simp only [live,Focus.entry,decideReply,Focus.world,Function.update_self] at yes
    split at yes
    · rename_i ok
      refine ⟨rfl,(WhirMultiFeedback.response _ _ _ _).mp ?_,bad,?_⟩
      · simpa only [bit,Sum.inr.injEq,Sum.inl.injEq] using yes
      · simp [fee,price,admission,live,Focus.entry,Focus.world,ok]
    · simp [bit] at yes
  · contradiction

theorem missed (live : d a.i = a.entry)
    (h : found a l op (decideReply t c (Z l) (d l) op) = none) :
    ¬ (l = a.i ∧ problem t c (Z l) (d l) op) := by
  rintro ⟨eq,bad⟩
  subst l
  rw [live] at bad h
  cases op <;> simp only [Focus.entry,problem,fault] at bad
  rename_i q
  have ok : matchesPair t a.j q := by
    by_contra no
    have yes := bad.1
    simp [decideReply,no,bit] at yes
  have no : ¬ correct q.table := fun good => bad.2 ⟨ok,good⟩
  simp [found,Focus.entry,bad.1,no] at h

theorem simulation (g : Game n) (W : ℕ) (live : d a.i = a.entry) :
    Covers R P (scan t c a g d W) w (bill t c Z g d W a.i) (alert t c Z a.i g d W) := by
  induction g generalizing d W with
  | stop => exact .inl ⟨id,rfl,le_rfl⟩
  | step l op f ih =>
    let r := decideReply t c (Z l) (d l) op
    let k := fee t c (Z l) (d l) op
    let m := action t c a d l op
    let d' := Function.update d l (advance (d l) op r)
    let b := bill t c Z (f r) d' (W-k) a.i
    let x := cost m w
    have paid : min W x ≤ (if l = a.i then min W k else 0) := by
      by_cases eq : l = a.i
      · rw [ite_eq_left eq]
        exact min_le_min le_rfl (actionRun t c a w d l op live).2
      · rw [ite_eq_right eq]
        simp only [x,m,action,ite_eq_right eq]
        exact min_le_right _ 0
    have obs := (measured W m w).1
    rw [show value m w = (r,k) from (actionRun t c a w d l op live).1] at obs
    let D := bill t c Z (.step l op f) d W a.i
    have allowance : min W x + b ≤ D := by
      unfold D
      rw [bill]
      exact (Nat.add_le_add_right paid _).trans (by
        change (if l = a.i then min W k else 0) + b ≤ if l = a.i then min W k + b else b
        split <;> omega)
    have charged : cost (meter W m) w = min W x := (measured W m w).2
    have ck : x ≤ k := (actionRun t c a w d l op live).2
    unfold m at obs charged
    by_cases room : k ≤ W
    · rw [ite_eq_left (ck.trans room)] at obs
      have enough : x + b ≤ D := by rwa [min_eq_right (ck.trans room)] at allowance
      rw [min_eq_right (ck.trans room)] at charged
      cases eq : found a l op r with
      | some q =>
        obtain ⟨_,yes,no,le⟩ := winning t c a w d l op live q eq
        refine Or.inr ⟨q,yes,no,?_,?_,?_⟩
        · simp only [scan,result,obs,ite_eq_left room,eq]
        · simp only [scan,charge,obs,charged,ite_eq_left room,eq]
          exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans enough) _
        · have e := (winning t c a w d l op live q eq).1
          exact le.trans (by rw [bill]; change k ≤ if l = a.i then min W k + b else b
                             rw [ite_eq_left e,min_eq_right room];omega)
      | none =>
        have no := missed t c a w d l op live eq
        have tail := ih r d' (W-k) (persists a d l op r live)
        rcases tail with ⟨safe,zero,small⟩|⟨q,yes,bad,hit,small,le⟩
        · refine Or.inl ⟨fun h => safe (h.2.resolve_left no),?_,?_⟩
          · simp only [scan,result,obs,ite_eq_left room,eq]; exact zero
          · simp only [scan,charge,obs,charged,ite_eq_left room,eq]
            exact (Nat.add_le_add_left small x).trans enough
        · refine Or.inr ⟨q,yes,bad,?_,?_,le.trans ((Nat.le_add_left _ _).trans enough)⟩
          · simp only [scan,result,obs,ite_eq_left room,eq]; exact hit
          · simp only [scan,charge,obs,charged,ite_eq_left room,eq]
            exact (Nat.add_le_add_left small x).trans (by rw [← Nat.add_assoc];exact Nat.add_le_add_right enough _)
    · have halt : ¬ alert t c Z a.i (.step l op f) d W := fun h => room h.1
      by_cases y : x ≤ W
      · rw [ite_eq_left y] at obs
        refine Or.inl ⟨halt,?_,?_⟩
        · simp only [scan,result,obs,ite_eq_right room];rfl
        · simp only [scan,charge,obs,charged,ite_eq_right room]
          exact (Nat.le_add_right _ _).trans allowance
      · rw [ite_eq_right y] at obs
        refine Or.inl ⟨halt,?_,?_⟩
        · simp only [scan,result,obs];rfl
        · simp only [scan,charge,obs,charged]
          exact (Nat.le_add_right _ _).trans allowance

end
end FormalProof4FHE.HasteBoots.WhirPooledScan

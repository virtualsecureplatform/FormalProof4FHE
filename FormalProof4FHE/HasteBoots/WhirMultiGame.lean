module
public import FormalProof4FHE.HasteBoots.WhirMultiFeedback

@[expose] public section
/-! One adaptive execution with a common oracle and a reusable public verifier.
The three counters record adversary commands, verifier commands and submissions
through the first accepted incorrect claim. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiGame
open InputIndexedOracle NativeTranscript
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value cost result charge)
open WhirHonestStreamProfile (Profile)
open WhirHonestStreamDesign (Request)
open WhirHonestStreamPrice (cap)
open WhirHonestParentChecked (accepted)
open WhirHonestStreamEightyPublic (correct)
open WhirMultiFeedback (check response)
open WhirHonestWorkVerifier (log append)
open WhirHonestQueryRank (inputs)
open WhirHonestWorkFocus (relevant)
open scoped Classical
noncomputable section

/-- A query phase can be any oracle program returning bytes. Its continuation
retains all previous values. Each submission chooses the entire request. -/
inductive Play where
  | stop
  | query (p : Program Input) (next : Input → Play)
  | submit (a : Request) (next : Bool → Play)

variable (r : Profile) (parse : Input → Option WhirPbsCase.Request) (w : World)

inductive Wins : Play → ℕ → ℕ → ℕ → Prop where
  | query {p : Program Input} {f : Input → Play} {q v n : ℕ}
      (tail : Wins (f (value p w)) q v n) :
      Wins (.query p f) (cost p w + q) v n
  | submit {a : Request} {f : Bool → Play} {q v n : ℕ} {b : Bool}
      (answer : b = true ↔ accepted r parse 9 a w)
      (safe : b = true → correct a.table)
      (tail : Wins (f b) q v n) :
      Wins (.submit a f) q (cost (check r parse a) w + v) (n+1)
  | win {a : Request} {f : Bool → Play}
      (ok : accepted r parse 9 a w) (bad : ¬ correct a.table) :
      Wins (.submit a f) 0 (cost (check r parse a) w) 1

/-- The address of a submission in the strategy is small even when the
request contains higher-universe fields. -/
abbrev Code := List (Input ⊕ Bool)

def route (fallback : Request) : Play → Code → Request
  | .query _ f, .inl x :: j => route fallback (f x) j
  | .submit a _, [] => a
  | .submit _ f, .inr b :: j => route fallback (f b) j
  | _, _ => fallback

def label {A B : Type} (p : Program A) (f : A → B) :=
  OracleProgram.bind p fun j => .pure (f j)

theorem label_value {A B : Type} (p : Program A) (f : A → B) :
    value (label p f) w = f (value p w) := by
  rw [label,result]; rfl

theorem label_log {A B : Type} (p : Program A) (f : A → B) :
    log (label p f) w = log p w := by
  rw [label,append]
  exact List.append_nil _

theorem label_cost {A B : Type} (p : Program A) (f : A → B) :
    cost (label p f) w = cost p w := congrArg List.length (label_log w p f)

/-- Stop at the first forgery using only the local claim predicate and
the public verification bit. -/
def extract : Play → Program Code
  | .stop => .pure []
  | .query p f => OracleProgram.bind p fun x =>
      label (extract (f x)) fun j => .inl x :: j
  | .submit a f => OracleProgram.bind (check r parse a) fun b =>
      if b = true ∧ ¬ correct a.table then .pure [] else
        label (extract (f b)) fun j => .inr b :: j

variable (fallback : Request) {s : Play} {q v n : ℕ}

theorem replay (h : Wins r parse w s q v n) :
    let p := extract r parse s
    cost p w = q + v ∧ accepted r parse 9 (route fallback s (value p w)) w ∧
      ¬ correct (route fallback s (value p w)).table := by
  induction h with
  | query tail ih =>
    simp only [extract,charge,result,label_cost,label_value,route,Nat.add_assoc]
    exact ⟨congrArg (_ + ·) ih.1,ih.2⟩
  | @submit a f q v n b ans safe tail ih =>
    have eq : value (check r parse a) w = b :=
      Bool.eq_iff_iff.mpr ((response r parse a w).trans ans.symm)
    have no : ¬ (b = true ∧ ¬ correct a.table) := fun h => h.2 (safe h.1)
    simp only [extract,charge,result,eq,ite_eq_right no,label_cost,label_value,route]
    exact ⟨by rw [ih.1];omega,ih.2⟩
  | @win a f ok bad =>
    have yes := (response r parse a w).mpr ok
    simp only [extract,charge,result,yes,true_and,ite_eq_left bad,Nat.zero_add]
    exact ⟨Nat.add_zero _,ok,bad⟩

theorem counts (h : Wins r parse w s q v n) :
    0 < n ∧ v ≤ n * cap := by
  induction h with
  | query _ ih => exact ih
  | @submit a f q v n b _ _ _ ih =>
    rw [Nat.add_mul,one_mul,Nat.add_comm (n * cap)]
    exact ⟨Nat.succ_pos _,Nat.add_le_add (WhirMultiFeedback.limit ..) ih.2⟩
  | win _ _ =>
    rw [one_mul]
    exact ⟨Nat.zero_lt_one,WhirMultiFeedback.limit ..⟩

theorem trials (h : Wins r parse w s q v n) (t : ℕ) :
    (inputs (relevant t) (log (extract r parse s) w)).card ≤ q + n * 71 := by
  induction h with
  | @query p f q v n tail ih =>
    rw [extract,append,label_log,Nat.add_assoc]
    exact (WhirHonestWorkVerifier.add ..).trans
      (Nat.add_le_add ((Finset.card_filter_le _ _).trans
        ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _))) ih)
  | @submit a f q v n b ans safe tail ih =>
    have eq : value (check r parse a) w = b :=
      Bool.eq_iff_iff.mpr ((response r parse a w).trans ans.symm)
    have no : ¬ (b = true ∧ ¬ correct a.table) := fun h => h.2 (safe h.1)
    rw [extract,append,eq,ite_eq_right no,label_log]
    refine (WhirHonestWorkVerifier.add ..).trans ?_
    exact (Nat.add_le_add (WhirMultiFeedback.trials ..) ih).trans (by omega)
  | @win a f ok bad =>
    have yes := (response r parse a w).mpr ok
    rw [extract,append,yes,ite_eq_left ⟨rfl,bad⟩]
    change (inputs _ (log _ w ++ [])).card ≤ _
    rw [List.append_nil]
    exact WhirMultiFeedback.trials ..

end
end FormalProof4FHE.HasteBoots.WhirMultiGame

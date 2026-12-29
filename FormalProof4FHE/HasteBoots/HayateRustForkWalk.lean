module
public import FormalProof4FHE.HasteBoots.HayateRustForks

@[expose] public section
/-!
# Remaining child capacity bounds every finite normal walk
-/
namespace FormalProof4FHE.HasteBoots.HayateRustForkWalk

open HayateRustMir HayateRustCalls HayateRustSource
open HayateRustFlow (Event)
open HayateRustForks
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {D : Type} {i j k pc : Nat} {m : Method} {r s : Register}
    {bb : Block} {xs ys : List (Tick D)} {ops : List Instruction} {op : Instruction}
    {ref : SiteRef} {arm : Arm} {exit : Destinations}
def expense (m : Method) : Tick D → Nat
  | .call ref _ _ => visit m ref
  | .test _ => 0

def total (m : Method) (xs : List (Tick D)) := (xs.map (expense m)).sum

theorem append (m : Method) (xs ys : List (Tick D)) :
    total m (xs ++ ys) = total m xs + total m ys := by simp [total]

theorem workers {worker : Option SiteRef} {d : Nat} {how : Poll}
    (h : Workers worker xs) (ok : flat m (.invoke ref d how worker) = true) :
    total m xs = 0 := by
  cases h with
  | none => rfl
  | callbacks r ys =>
    have free : visit m r = 0 := beq_iff_eq.mp ok
    induction ys with
    | nil => rfl
    | cons _ _ ih =>
      rw [visits,List.map_cons,total,List.map_cons,List.sum_cons,expense,free,Nat.zero_add]
      exact ih

theorem step (h : Step op r xs s) (ok : flat m op = true) :
    total m xs = price m op := by
  cases h with
  | put | unwrap => rfl
  | visit => simp [total,expense,price]
  | invoke _ _ _ _ _ _ calls =>
    rw [append,workers calls ok];simp [total,expense,price]

theorem block (h : Steps ops r xs s) (ok : ops.all (flat m) = true) :
    total m xs = charge m ops := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    rw [append,step h head,ih tail]
    simp [charge]

theorem marker (x : D) (e : Option SiteRef) (m : Method) :
    total m (markers x e) = hook m e := by
  cases e <;> simp [total,markers,expense,hook]

theorem tests (m : Method) (gs : List Guard) :
    total m (gs.map (Tick.test (D := D))) = 0 := by
  induction gs <;> simp_all [total,expense]

theorem leave (h : Exit m bb s exit ys pc) (ok : fits m i j k exit = true) :
    j + total m ys + credit i pc ≤ k := by
  cases h with
  | goto => exact of_decide_eq_true ok
  | branch x taken _ =>
    rw [append,tests,Nat.zero_add,marker]
    exact of_decide_eq_true (List.all_eq_true.mp ok _ taken)

/-- Every finite walk satisfies the child bound, including unbounded
loops, failed poll outcomes and arbitrarily many Rayon callbacks. -/
theorem enough (walk : Walk (methods i) pc r xs) :
    total (methods i) xs ≤ credit i pc := by
  induction walk with
  | done => exact Nat.zero_le _
  | enter hit body term _ ih =>
    obtain ⟨free,fits⟩ := checked hit
    rw [append,append,block body free]
    exact Nat.le_trans (Nat.add_le_add_left ih _) (leave term fits)

theorem four (walk : Walk (methods i) 1 r xs) : total (methods i) xs ≤ 4 :=
  Nat.le_trans (enough walk) (bound i)
end
end FormalProof4FHE.HasteBoots.HayateRustForkWalk

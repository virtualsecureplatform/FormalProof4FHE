module
public import FormalProof4FHE.HasteBoots.HayateRustRayon
public import FormalProof4FHE.HasteBoots.HayateRustLoopOrder

@[expose] public section
/-!
# Recover the indexed range from an arbitrary successful worker order
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSchedules

open HayateRustMir HayateRustSource HayateRustRayon HayateRustCalls
open HayateRustRun HayateRustFlow
open HayateRustLoopOrder (runs check)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {xs : List (Span α S)} {lo n : Nat} {env : Value α}
    {es : List (Line α S)}
def number (j : Nat) : Value α := .fields [.word j]

def ticket (q : Span α S) := q.call.arg 1

/-- A successful schedule can be put in producer order. The actual
    callbacks in the frame retain their original order. -/
theorem producer (calls : ∀ q ∈ xs, q.call.arg 0 = env)
    (order : (xs.map ticket).Perm ((List.range' lo n).map number)) :
    ∃ ops, Bridge env lo n ops true ∧ Operation.cancel ∉ ops ∧ xs.Perm (actions ops) := by
  induction n generalizing lo xs with
  | zero =>
    have len := order.length_eq
    simp only [List.length_map,List.length_range'] at len
    cases List.length_eq_zero_iff.mp len
    exact ⟨[],.empty _,by simp,.refl _⟩
  | succ n ih =>
    rw [List.range'_succ,List.map_cons] at order
    obtain ⟨q,hq,index⟩ := List.mem_map.mp (order.symm.subset List.mem_cons_self)
    have key : q.call.arg 0 = env := calls _ hq
    obtain ⟨pre,tail,rfl⟩ := List.append_of_mem hq
    have move : (pre ++ q :: tail).Perm (q :: (pre ++ tail)) := List.perm_middle
    have sorted := (move.symm.map ticket).trans order
    rw [List.map_cons,index] at sorted
    obtain ⟨ops,bridge,active,perm⟩ := ih (lo := lo+1) (xs := pre ++ tail)
      (fun v h => calls _ (move.symm.subset (List.mem_cons_of_mem _ h))) sorted.cons_inv
    exact ⟨.invoke q :: ops,.consume ⟨key,index⟩ bridge,by simp [active],
      move.trans (List.Perm.cons q perm)⟩

theorem drive {q : Span α S} (range : q.call.arg 0 = .fields [.word 0,.word n])
    (calls : ∀ r ∈ invocations 3 es, r.call.arg 0 = q.call.arg 1)
    (order : ((invocations 3 es).map ticket).Perm ((List.range n).map number)) :
    Drive 3 es q := by
  rw [List.range_eq_range'] at order
  obtain ⟨ops,bridge,active,perm⟩ := producer calls order
  exact ⟨0,n,ops,range,bridge,fun h => (active h).elim,perm⟩

def valid : Terminator → Bool
  | .invoke _ (.parallel site cb) _ => site.letter == 1 && cb.letter == 3
  | _ => true

theorem indexed (h : Ranges 1 3 es) : Indexed (methods tablePaths.id) es := by
  have all : (methods tablePaths.id).blocks.all (fun b => valid b.endOp) = true :=
    by decide +kernel
  intro b member d site cb target eq
  have hit := List.all_eq_true.mp all _ member
  rw [eq] at hit
  obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp hit
  rw [beq_iff_eq.mp yes,beq_iff_eq.mp no]
  exact h
def mark (q l : Nat) := some (if l = 1 then q+1 else q)

def state (pc : Nat) := if pc ∈ [0,7,8] then 1 else 0

theorem count (ls : List Nat) (start : Nat) :
    runs mark start ls = some (start + (ls.filter (· == 1)).length) := by
  induction ls generalizing start with
  | nil => rfl
  | cons y ys ih =>
    by_cases eq : y = 1
    · simp only [runs,List.foldlM_cons,mark,eq,ite_true,List.filter_cons,beq_self_eq_true,
        List.length_cons,Option.bind_eq_bind,Option.bind_some]
      exact (ih _).trans (by congr 1;omega)
    simp only [runs,List.foldlM_cons,mark,ite_eq_right eq,List.filter_cons,
      beq_iff_eq,Option.bind_eq_bind,Option.bind_some]
    exact ih _

theorem single (h : Accepts (library tablePaths.id).code es) :
    ((es.map Event.letter).filter (· == 1)).length = 1 := by
  have ok : check (library tablePaths.id).code mark state = true := by decide +kernel
  obtain ⟨_,path⟩ := h
  have hit := HayateRustLoopOrder.valid ok path
  rw [count] at hit
  change some (0 + _) = some 1 at hit
  simpa using hit

def issued (n : Nat) (es : List (Line α S)) : List (Value α) :=
  ((es.map Event.letter).filter (· == 1)).flatMap fun _ => (List.range n).map number

theorem requested (h : Accepts (library tablePaths.id).code es) :
    issued (α := α) n es = (List.range n).map number := by
  obtain ⟨l,eq⟩ := List.length_eq_one_iff.mp (single h)
  rw [issued,eq]
  simp
/-- An equation on any segment of the method, including a single
    invocation of the range scheduler and its completed workers. -/
def Balanced (n : Nat) (es : List (Line α S)) :=
  ((invocations 3 es).map ticket).Perm (issued n es)

theorem Balanced.append {xs ys : List (Line α S)}
    (x : Balanced n xs) (y : Balanced n ys) : Balanced n (xs ++ ys) := by
  unfold Balanced invocations issued at *
  simp only [List.filter_append,List.map_append,List.flatMap_append]
  exact List.Perm.append x y

theorem Balanced.complete (run : Accepts (library tablePaths.id).code es)
    (balance : Balanced n es) {q : Span α S}
    (range : q.call.arg 0 = .fields [.word 0,.word n])
    (calls : ∀ r ∈ invocations 3 es, r.call.arg 0 = q.call.arg 1) :
    Drive 3 es q := by
  unfold Balanced at balance
  rw [requested run] at balance
  exact drive range calls balance

def fits : Instruction → Bool
  | .put .. | .unwrap .. => true
  | .visit ref => ref.letter == 2
  | .invoke ref _ _ (some cb) => ref.letter == 1 && cb.letter == 3 && cb.point == 9
  | _ => false

theorem fitted {b : Block} (hit : b ∈ (methods tablePaths.id).blocks) :
    b.instructions.all fits = true ∧
      (match b.endOp with | .bool _ _ _ (some _) => false | _ => true) = true := by
  have ok : (methods tablePaths.id).blocks.all (fun b => b.instructions.all fits &&
      match b.endOp with | .bool _ _ _ (some _) => false | _ => true) = true := by decide +kernel
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok b hit)
end
end FormalProof4FHE.HasteBoots.HayateRustSchedules

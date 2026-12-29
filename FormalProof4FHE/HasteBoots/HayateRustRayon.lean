module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Blocks

@[expose] public section
/-!
# Rayon indexed ranges on a successful WHIR table check

The usize producer splits at the midpoint and either half may be
executed first. A worker can observe cancellation through the shared
flag. A true load must have some source store in the same invocation.
No synchronisation order between independent groups is needed here.

This models the external range iterator, not its implementation of
thread scheduling. Callback bodies execute in the verifier semantics.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustRayon
open HayateRustCalls HayateRustRun HayateRustFlow

noncomputable section
variable {α S : Type}

inductive Operation (α S : Type)
  | cancel
  | store
  | invoke (q : Span α S)

def Applied (env : Value α) (j : Nat) (q : Span α S) :=
  q.call.arg 0 = env ∧ q.call.arg 1 = .fields [.word j]

/-- The range starts at `lo` and has length `n`. Cancelling an empty
folder returns the identity. A failed Result sets the shared flag. The
join propagates either error. A leaf may fold several items locally. -/
inductive Bridge (env : Value α) : Nat → Nat → List (Operation α S) → Bool → Prop
  | empty (lo) : Bridge env lo 0 [] true
  | full (lo n) : Bridge env lo n [.cancel] true
  | failed {lo n q} (item : Applied env lo q) :
      Bridge env lo (n+1) [.invoke q,.store] false
  | consume {lo n q ys ok} (item : Applied env lo q)
      (rest : Bridge env (lo+1) n ys ok) :
      Bridge env lo (n+1) (.invoke q :: ys) ok
  | split {lo n xs ys a b}
      (left : Bridge env lo (n/2) xs a)
      (right : Bridge env (lo+n/2) (n-n/2) ys b) :
      Bridge env lo n (xs ++ ys) (a && b)

/-- The flag starts false and only failed workers store true.
This weak condition on relaxed atomic loads allows stale reads. -/
def Reads (xs : List (Operation α S)) :=
  Operation.cancel ∈ xs → Operation.store ∈ xs

def actions (xs : List (Operation α S)) : List (Span α S) :=
  xs.filterMap (fun a => match a with | .invoke q => some q | _ => none)

variable {env : Value α} {lo n : Nat} {xs ys : List (Operation α S)} {ok : Bool}

theorem Bridge.no_store (h : Bridge env lo n xs ok) (yes : ok = true) :
    Operation.store ∉ xs := by
  induction h with
  | empty | full => simp
  | failed => contradiction
  | consume _ _ ih => simpa using ih yes
  | split _ _ a b =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp yes
    simp [a l,b r]
def index (q : Span α S) := ((q.call.arg 1).get 0).num

theorem Applied.index_eq {q : Span α S} (h : Applied env lo q) : index q = lo := by
  rw [index,h.2]
  rfl

theorem Bridge.sequence (h : Bridge env lo n xs ok) (yes : ok = true)
    (clear : Operation.cancel ∉ xs) :
    (actions xs).map index = List.range' lo n ∧
    ∀ q ∈ actions xs, Applied env (index q) q := by
  induction h with
  | empty => simp [actions]
  | full => exact (clear List.mem_cons_self).elim
  | failed => contradiction
  | @consume lo n q ys ok item _ ih =>
    obtain ⟨eq,each⟩ := ih yes (fun mem => clear (List.mem_cons_of_mem _ mem))
    have result : actions (Operation.invoke q :: ys) = q :: actions ys := rfl
    rw [result,List.map_cons,eq,item.index_eq,List.range'_succ]
    refine ⟨rfl,?_⟩
    intro u mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [item.index_eq]
      exact item
    exact each u mem
  | @split lo n xs ys a b _ _ ihl ihr =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨hl,vl⟩ := ihl l (fun mem => clear (List.mem_append_left _ mem))
    obtain ⟨hr,vr⟩ := ihr r (fun mem => clear (List.mem_append_right _ mem))
    have result : actions (xs ++ ys) = actions xs ++ actions ys := List.filterMap_append
    rw [result,List.map_append,hl,hr,List.range'_append_1,show n/2+(n-n/2) = n by omega]
    exact ⟨rfl,fun q mem => (List.mem_append.mp mem).elim (vl q) (vr q)⟩
/-- The verifier log lists completed invocations in a linearization
of the parallel tasks. Schedule order is unrestricted. -/
def invocations (worker : Nat) (es : List (Line α S)) :=
  (es.filter fun e => e.letter == worker && e.passed).map Event.data

def Drive (worker : Nat) (es : List (Line α S)) (q : Span α S) :=
  ∃ (lo hi : Nat) (ops : List (Operation α S)),
    q.call.arg 0 = .fields [.word lo,.word hi] ∧
    Bridge (q.call.arg 1) lo (hi-lo) ops true ∧ Reads ops ∧
    (invocations worker es).Perm (actions ops)

def Ranges (site worker : Nat) (es : List (Line α S)) :=
  ∀ q, (⟨site,true,q⟩ : Line α S) ∈ es → Drive worker es q

variable {q : Span α S} {worker hi : Nat} {es : List (Line α S)}

theorem Drive.exactly (d : Drive worker es q)
    (bounds : q.call.arg 0 = .fields [.word lo,.word hi]) :
    let vs := invocations worker es
    (vs.map index).Perm (List.range' lo (hi-lo)) ∧
    (vs.map index).Nodup ∧ (∀ r ∈ vs, Applied (q.call.arg 1) (index r) r) := by
  obtain ⟨l,h,t,eq,run,reads,lin⟩ := d
  have same := Value.fields.inj (eq.symm.trans bounds)
  simp only [List.cons.injEq,Value.word.injEq,and_true] at same
  obtain ⟨rfl,rfl⟩ := same
  have clear : Operation.cancel ∉ t := fun mem => run.no_store rfl (reads mem)
  obtain ⟨order,each⟩ := run.sequence rfl clear
  have perm := lin.map index
  rw [order] at perm
  exact ⟨perm,perm.nodup_iff.mpr (List.nodup_range' 1),fun r hr => each r (lin.mem_iff.mp hr)⟩
theorem Drive.invoked {i : Nat} (d : Drive worker es q)
    (bounds : q.call.arg 0 = .fields [.word lo,.word hi])
    (low : lo ≤ i) (high : i < hi) :
    ∃ r, (⟨worker,true,r⟩ : Line α S) ∈ es ∧ Applied (q.call.arg 1) i r := by
  obtain ⟨perm,_,each⟩ := d.exactly bounds
  have hi : i ∈ (invocations worker es).map index := by
    rw [perm.mem_iff,List.mem_range'_1]
    omega
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp hi
  have h := each r hr
  rw [eq] at h
  obtain ⟨⟨k,b,t⟩,mem,rfl⟩ := List.mem_map.mp hr
  obtain ⟨inList,pass⟩ := List.mem_filter.mp mem
  change (k == worker && b) = true at pass
  simp only [Bool.and_eq_true,beq_iff_eq] at pass
  obtain ⟨rfl,rfl⟩ := pass
  exact ⟨_,inList,h⟩
open HayateRustMir HayateRustSource

/-- Select iterator/callback pairs using the actual basic block opcode. -/
def Indexed (m : Method) (es : List (Line α S)) :=
  ∀ b ∈ m.blocks, ∀ d site cb target,
    b.endOp = .invoke d (.parallel site cb) target → Ranges site.letter cb.letter es

theorem table (run : Indexed (methods tablePaths.id) es) : Ranges 1 3 es := by
  have block : ∃ b ∈ (methods tablePaths.id).blocks,
      b.endOp = .invoke 0 (.parallel ⟨1,0,8⟩ ⟨3,0,9⟩) 6 :=
    ⟨(methods tablePaths.id).blocks[2]'(by decide),
      List.getElem_mem (by decide : 2 < (methods tablePaths.id).blocks.length),rfl⟩
  obtain ⟨b,hb,eq⟩ := block
  exact run b hb _ _ _ _ eq
end
end FormalProof4FHE.HasteBoots.HayateRustRayon

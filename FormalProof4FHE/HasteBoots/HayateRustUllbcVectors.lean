module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcVectorSites

@[expose] public section
/-!
# Evaluate the extracted Rust Vec helpers on the current arguments and heap
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcVectors

open HayateRustSource (sourceBody siteHooks releaseLayout count resultImplementation
  workerProducer vectorImplementation VecOp)
open HayateRustUllbc (BasicBlock Invocation Target Operand)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcHeap (Datum Address Heap)
open HayateRustUllbcInput (call usize)
open HayateRustUllbcResultSites (external)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcLocalLibrary (Local library local_call replay)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcVectorSites (raw identified)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcDriver (Handler Receipt invoke answer)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write store load_store replace)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d u : Nat} {bb : BasicBlock} {inv : Invocation} {op : VecOp}
variable {S : Type} {x : Datum} {a : Address} {mem after post out : Heap}
    {xs vs : List Datum} {ans : Reply} {req : Request} {n fuel depth : Nat}
    {cleanup : Dispose} {lib : Imports S} {p : Local} {s t : S} {ev : Option Receipt}
    {orders : Order S} {env : Handler S}
/-- Read a thin reference after argument moves. Slice pointers and
    arrays are distinct from a reference to a Rust Vec. -/
def items (mem : Heap) (a : Address) : Option (List Datum) := do
  let .vector xs ← a.load mem | none
  if xs.length < 2^64 then some xs else none

def borrowed (mem : Heap) (a : Address) : Option Reply := do
  let xs ← items mem a
  return ⟨.pointer a (some xs.length),[]⟩

def element (mem : Heap) (a : Address) (n : Nat) : Option Reply := do
  let xs ← items mem a
  let _ ← (← xs[n]?).present
  return ⟨.pointer (.element a n) none,[]⟩

def update (xs : List Datum) : Reply := ⟨.tuple [],[.update (.arg 0) (.vector xs)]⟩

/-- Normal returns only. The heap records contents, with allocation
    capacity and resource failures abstracted away. A write always
    targets the first argument of a mutable Vec operation. -/
def eval (mem : Heap) : VecOp → List Datum → Option Reply
  | .deref, [.pointer a none] | .derefMut, [.pointer a none]
  | .asSlice, [.pointer a none] => borrowed mem a
  | .index, [.pointer a none,.bits n] | .indexMut, [.pointer a none,.bits n] => element mem a n
  | .new, [] => some ⟨.vector [],[]⟩
  | .withCapacity, [.bits n] =>
    if n < 2^64 then some ⟨.vector [],[]⟩ else none
  | .push, [.pointer a none,x] => do
    let xs ← items mem a
    let y ← x.present
    if xs.length + 1 < 2^64 then some (update (xs ++ [y])) else none
  | .reserve, [.pointer a none,.bits n] => do
    let xs ← items mem a
    if xs.length + n < 2^64 then some ⟨.tuple [],[]⟩ else none
  | .clear, [.pointer a none] => do
    let _ ← items mem a
    return update []
  | _,_ => none

def install (p : Local) : Local :=
  { p with functions := fun i j mem req =>
    match req.func with
    | .direct d =>
      match vectorImplementation d with
      | some op => eval mem op req.values
      | none => p.functions i j mem req
    | _ => p.functions i j mem req }

theorem run (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (sel : raw inv.func = some (d,op))
    (moved : prepare mem inv = some (req,after)) :
    handler (library (producing (install p)) lib) cleanup fuel depth i bb.number s after req =
      (eval after op req.values).map (fun reply => (reply,s)) := by
  obtain ⟨fn,vec,off,plain,worker,_⟩ := identified top hit term sel
  obtain ⟨_,_,_,got,_⟩ := HayateRustUllbcCall.prepared moved
  rw [fn,HayateRustUllbcCall.resolve] at got
  have func := (Prod.mk.inj (Option.some.inj got)).1.symm
  rw [local_call top hit off term moved]
  simp only [replay,producing,install,func,plain,worker,vec]
theorem answered (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (sel : raw inv.func = some (d,op))
    (moved : prepare mem inv = some (req,after)) :
    answer (handler (libraryFor (install p) orders env) cleanup fuel depth) i bb.number s after req =
      (eval after op req.values).map (fun r => (r,s,some ⟨after,req,r⟩)) := by
  obtain ⟨_,_,_,_,_,ext,_⟩ := identified top hit term sel
  rw [answer,(HayateRustUllbcCall.prepared moved).1]
  cases h : call inv with
  | none => rw [h] at ext; contradiction
  | some val =>
    rw [h] at ext
    cases val <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_some,libraryFor,run top hit term sel moved]
    cases eval after op req.values <;> rfl

theorem executed (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (sel : raw inv.func = some (d,op))
    (ok : invoke (handler (libraryFor (install p) orders env) cleanup fuel depth)
      i bb.number s mem inv = some (out,t,ev)) :
    ∃ req after r changed,
      prepare mem inv = some (req,after) ∧ eval after op req.values = some r ∧
      effects after req.values r.changes = some changed ∧
      write changed inv.dest r.value = some out ∧ t = s ∧ ev = some ⟨after,req,r⟩ := by
  rw [invoke] at ok
  obtain ⟨⟨req,after⟩,moved,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨r,t',ev'⟩,got,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [answered top hit term sel moved] at got
  obtain ⟨ans,used,eq⟩ := Option.map_eq_some_iff.mp got
  cases eq
  obtain ⟨v,present,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨changed,fx,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨wrote,store,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rw [← HayateRustUllbcBranchReads.present present] at store
  exact ⟨_,_,_,_,moved,used,fx,store,rfl,rfl⟩
theorem items_iff :
    items mem a = some xs ↔ a.load mem = some (.vector xs) ∧ xs.length < 2^64 := by
  constructor
  · intro ok
    rw [items] at ok
    obtain ⟨v,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases v <;> try contradiction
    simp only at ok
    split at ok
    · cases ok; exact ⟨read,by assumption⟩
    · contradiction
  · rintro ⟨read,len⟩
    simp only [items,read,Option.bind_eq_bind,Option.bind_some,ite_eq_left len]

theorem borrowed_iff :
    borrowed mem a = some ans ↔ ∃ xs, a.load mem = some (.vector xs) ∧ xs.length < 2^64 ∧
      ans = ⟨.pointer a (some xs.length),[]⟩ := by
  constructor
  · intro ok
    obtain ⟨xs,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ⟨xs,(items_iff.mp read).1,(items_iff.mp read).2,rfl⟩
  · rintro ⟨xs,read,len,rfl⟩
    rw [borrowed,items_iff.mpr ⟨read,len⟩]
    rfl

theorem reads_slice (ok : borrowed mem a = some ans) :
    ∃ xs, a.load mem = some (.vector xs) ∧
      (ans.value.target.bind (Address.load mem)) = some (.array xs) ∧ ans.changes = [] := by
  obtain ⟨xs,read,_,rfl⟩ := borrowed_iff.mp ok
  refine ⟨xs,read,?_,rfl⟩
  simp [Datum.target,Address.load,read,Datum.elements]

theorem element_iff :
    element mem a n = some ans ↔
      ∃ xs v, a.load mem = some (.vector xs) ∧ xs.length < 2^64 ∧
        xs[n]?.bind Datum.present = some v ∧ ans = ⟨.pointer (.element a n) none,[]⟩ := by
  constructor
  · intro ok
    obtain ⟨xs,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨val,atIndex,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,valid,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ⟨xs,v,(items_iff.mp read).1,(items_iff.mp read).2,by rw [atIndex]; exact valid,rfl⟩
  · rintro ⟨xs,v,read,len,e,rfl⟩
    obtain ⟨val,atIndex,valid⟩ := Option.bind_eq_some_iff.mp e
    simp only [element,items_iff.mpr ⟨read,len⟩,Option.bind_eq_bind,Option.bind_some,atIndex,valid]
    rfl

theorem at_element (ok : element mem a n = some ans) :
    ∃ xs v, a.load mem = some (.vector xs) ∧ n < xs.length ∧ xs[n]? = some v ∧
      ans.value.target.bind (Address.load mem) = some v ∧ ans.changes = [] := by
  obtain ⟨xs,v,read,_,e,rfl⟩ := element_iff.mp ok
  obtain ⟨val,atIndex,valid⟩ := Option.bind_eq_some_iff.mp e
  have eq := HayateRustUllbcBranchReads.present valid
  subst val
  refine ⟨xs,v,read,(List.getElem?_eq_some_iff.mp atIndex).1,atIndex,?_,rfl⟩
  simp only [Datum.target,Address.load,read,Datum.elements,Option.bind_eq_bind,Option.bind_some,
    atIndex,valid]
theorem push_iff :
    eval mem .push [.pointer a none,x] = some ans ↔
      ∃ xs, a.load mem = some (.vector xs) ∧ xs.length + 1 < 2^64 ∧
        x.present = some x ∧ ans = update (xs ++ [x]) := by
  constructor
  · intro ok
    rw [eval] at ok
    obtain ⟨xs,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,valid,ok⟩ := Option.bind_eq_some_iff.mp ok
    have eq := HayateRustUllbcBranchReads.present valid
    subst v
    split at ok
    · cases ok; exact ⟨xs,(items_iff.mp read).1,by assumption,valid,rfl⟩
    · contradiction
  · rintro ⟨xs,read,len,valid,rfl⟩
    have lt : xs.length < 2^64 := by omega
    simp only [eval,items_iff.mpr ⟨read,lt⟩,Option.bind_eq_bind,Option.bind_some,valid,ite_eq_left len]

theorem pushing (ok : eval mem .push [.pointer a none,x] = some ans)
    (wrote : effects mem [.pointer a none,x] ans.changes = some post) :
    ∃ xs, a.load mem = some (.vector xs) ∧
      a.load post = some (.vector (xs ++ [x])) ∧ ans.value = .tuple [] := by
  obtain ⟨xs,read,_,_,rfl⟩ := push_iff.mp ok
  have write : store mem a (.vector (xs ++ [x])) = some post := by
    change (store mem a (.vector (xs ++ [x]))).bind (fun w => some w) = some post at wrote
    obtain ⟨_,step,eq⟩ := Option.bind_eq_some_iff.mp wrote
    cases eq
    exact step
  exact ⟨xs,read,load_store write,rfl⟩

theorem cleared (ok : eval mem .clear [.pointer a none] = some ans)
    (wrote : effects mem [.pointer a none] ans.changes = some post) :
    ∃ xs, a.load mem = some (.vector xs) ∧ a.load post = some (.vector []) ∧
      ans.value = .tuple [] := by
  rw [eval] at ok
  obtain ⟨xs,read,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  have write : store mem a (.vector []) = some post := by
    change (store mem a (.vector [])).bind (fun w => some w) = some post at wrote
    obtain ⟨_,step,eq⟩ := Option.bind_eq_some_iff.mp wrote
    cases eq
    exact step
  exact ⟨xs,(items_iff.mp read).1,load_store write,rfl⟩

theorem reservation (ok : eval mem .reserve [.pointer a none,.bits n] = some ans) :
    ∃ xs, a.load mem = some (.vector xs) ∧ xs.length + n < 2^64 ∧ ans = ⟨.tuple [],[]⟩ := by
  rw [eval] at ok
  obtain ⟨xs,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · cases ok; exact ⟨xs,(items_iff.mp read).1,by assumption,rfl⟩
  · contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcVectors

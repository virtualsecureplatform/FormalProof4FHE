module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcHashState

@[expose] public section
/-!
# Bind each hash invocation to its arguments, writes and returned digest
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcHashCall

open HayateRustSource (HashFamily HashOp hashImplementation hashLayout sourceBody siteHooks count
  resultImplementation workerImplementation)
open HayateRustUllbc (Target BasicBlock Invocation)
open HayateRustUllbcCall (Request Reply Service prepare)
open HayateRustUllbcHeap (Datum Heap Address Root)
open HayateRustUllbcDigestSites (Digests hashing separate)
open HayateRustUllbcTargets (index)
open HayateRustUllbcResultSites (external)
open HayateRustUllbcInput (call)
open HayateRustUllbcProjection (Hook)
open HayateRustUllbcCallSites (primary)
open HayateRustMir (SiteRef)
open HayateRustUllbcHashSites (raw identified)
open HayateRustUllbcEffects (effects destination)
open HayateRustUllbcStore (store load_store write)
open HayateRustUllbcStack (handler)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcWorkerAdapters (active)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcDriver (Handler Receipt invoke answer)
open HayateRustUllbcHashState (Bytes Output Read eval service update digest owner encode)
open HayateRustUllbcStack (children)
open HayateRustUllbcWorkerLibrary (scheduled)
open HayateRustUllbcWorkerTargets (resolve)
open HayateRustUllbcTargets (implementation)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d u n : Nat} {f : HashFamily} {op : HashOp} {bb : BasicBlock}
    {inv : Invocation} {req : Request} {ans : Reply} {mem after post : Heap}
variable {S : Type} {s t : S} {fuel depth : Nat}
    {cleanup : Dispose} {p : Local} {orders : Order S} {env : Handler S}
    {a b : Address} {xs ys : List Datum} {v : Datum} {ev : Option Receipt}
variable {read : Read} {out : Heap}
theorem run (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (sel : raw inv.func = some (d,f,op))
    (moved : prepare mem inv = some (req,after)) :
    handler (libraryFor p orders (separate (service read) env)) cleanup fuel depth
      i bb.number s after req =
      (eval read after f op req.values).map (fun reply => (reply,s)) := by
  obtain ⟨fn,hash,known,⟨ref,onSite⟩,_,private₀,worker,_⟩ := identified top hit term sel
  obtain ⟨same,_,_,got,_⟩ := HayateRustUllbcCall.prepared moved
  rw [fn,HayateRustUllbcCall.resolve] at got
  have func := (Prod.mk.inj (Option.some.inj got)).1.symm
  have outside : implementation i bb.number req.func = none := by rw [func]; exact private₀
  have plain : resolve req.func = none := by
    rw [func,resolve,HayateRustUllbcWorkerTargets.lookup,worker]
    rfl
  rw [HayateRustUllbcStack.foreign outside,libraryFor,active top hit term onSite moved,
    scheduled,plain]
  simp only [separate,same,known,ite_true,service,func,hash,Option.bind_eq_bind,Option.bind_some]

theorem answered (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (sel : raw inv.func = some (d,f,op))
    (moved : prepare mem inv = some (req,after)) :
    answer (handler (libraryFor p orders (separate (service read) env)) cleanup fuel depth)
      i bb.number s after req =
      (eval read after f op req.values).map (fun r => (r,s,some ⟨after,req,r⟩)) := by
  obtain ⟨_,_,_,_,ext,_⟩ := identified top hit term sel
  rw [answer,(HayateRustUllbcCall.prepared moved).1]
  cases h : call inv with
  | none => rw [h] at ext; contradiction
  | some val =>
    rw [h] at ext
    cases val <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_some,run top hit term sel moved]
    cases eval read after f op req.values <;> rfl
theorem executed (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (sel : raw inv.func = some (d,f,op))
    (ok : invoke (handler (libraryFor p orders (separate (service read) env)) cleanup fuel depth)
      i bb.number s mem inv = some (out,t,ev)) :
    ∃ req after r changed,
      prepare mem inv = some (req,after) ∧ eval read after f op req.values = some r ∧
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

theorem output (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (sel : raw inv.func = some (d,f,.reset))
    (ok : invoke (handler (libraryFor p orders (separate (service read) env)) cleanup fuel depth)
      i bb.number s mem inv = some (out,t,ev)) :
    ∃ req after a msg changed, prepare mem inv = some (req,after) ∧
      req.values = [.pointer a none] ∧ a.load after = some (owner f msg) ∧
      store after a (owner f []) = some changed ∧
      write changed inv.dest (digest (read f msg)) = some out ∧ t = s ∧
      ev = some ⟨after,req,update f [] (digest (read f msg))⟩ := by
  obtain ⟨rq,next,r,changed,moved,done,fx,assigned,same,record⟩ := executed top hit term sel ok
  obtain ⟨a,msg,vals,get,rfl⟩ := HayateRustUllbcHashState.reset_result done
  rw [vals] at fx
  exact ⟨rq,next,a,msg,changed,moved,vals,get,HayateRustUllbcHashState.effect_iff.mp fx,
    assigned,same,record⟩

theorem absorbed (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (sel : raw inv.func = some (d,f,.update))
    (ok : invoke (handler (libraryFor p orders (separate (service read) env)) cleanup fuel depth)
      i bb.number s mem inv = some (out,t,ev)) :
    ∃ req after a b n msg data changed, prepare mem inv = some (req,after) ∧
      req.values = [.pointer a none,.pointer b (some n)] ∧ a.load after = some (owner f msg) ∧
      (Address.slice b n).load after = some (.array (encode data)) ∧ data.length = n ∧
      store after a (owner f (msg ++ data)) = some changed ∧
      write changed inv.dest (.tuple []) = some out ∧ t = s ∧
      ev = some ⟨after,req,update f (msg ++ data) (.tuple [])⟩ := by
  obtain ⟨rq,next,r,changed,moved,done,fx,assigned,same,record⟩ := executed top hit term sel ok
  have found : ∃ a b n, rq.values = [.pointer a none,.pointer b (some n)] := by
    unfold eval at done
    split at done <;> try contradiction
    exact ⟨_,_,_,by assumption⟩
  obtain ⟨a,b,n,vals⟩ := found
  rw [vals] at fx done
  obtain ⟨msg,data,get,bytes,rfl⟩ := HayateRustUllbcHashState.update_iff.mp done
  exact ⟨rq,next,a,b,n,msg,data,changed,moved,vals,get,bytes,
    HayateRustUllbcHashState.message_length (HayateRustUllbcHashState.message_iff.mpr bytes),
    HayateRustUllbcHashState.effect_iff.mp fx,assigned,same,record⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcHashCall

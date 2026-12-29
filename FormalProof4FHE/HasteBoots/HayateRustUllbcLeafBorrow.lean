module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafSlots

@[expose] public section
/-!
# Identify the accumulator, its mutable borrow and the exact child reply
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafBorrow

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Operand Place)
open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcSlotEffects (intact arguments moved body exit)
open HayateRustUllbcReadOnlyCalls (Quiet keeps)
open HayateRustUllbcGuards (separate avoids follow need)
open HayateRustUllbcSeparate (writing taking)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuardTail (SafeDrop dropped later)
open HayateRustUllbcHashState (Output digest Read service Bytes)
open HayateRustUllbcCall (Reply Request prepare prepared)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports Child handler children)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcReplay (Good completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcStackReturn (at_site Returned)
open HayateRustUllbcGuardMoves (original transferred)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcDigestReturns (Produced library)
open HayateRustUllbcStore (replace root_eq write)
open HayateRustUllbcLeafSlots
open HayateRustUllbcVectorSites (raw)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {a : Reply} {ev : Option Receipt} {xs : List Datum}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {child : Child S} {read : Read} {e : End} {v : Datum} {z : Output}
variable {eval : Eval} {req : Request} {cur : Heap}
variable {ds : List Output} {msg : Bytes}
theorem entered (ran : block h cleanup method bb mem s = some r)
    (term : bb.exit = .call inv j u) :
    ∃ cur, bb.body.foldlM step mem = some cur ∧
      invoke h method bb.number s cur inv = some (r.heap,r.state,r.receipt) := by
  obtain ⟨cur,after,body,called,last⟩ := completed ran
  rw [term] at called last
  rw [← (Prod.mk.inj (Option.some.inj last)).2]
  exact ⟨_,body,called⟩

theorem empty (ran : Run eval p orders read env cleanup fuel depth start mem s = some r) :
    r.heap (.localSlot 19) = vector [] := by
  have term : ∃ inv, start.exit = .call inv 15 14 ∧
      raw inv.func = some (702,.withCapacity) ∧ inv.dest.direct = some 19 := ⟨_,rfl,rfl,rfl⟩
  obtain ⟨inv,call,kind,dst⟩ := term
  obtain ⟨_,_,done⟩ := entered ran call
  obtain ⟨req,after,a,changed,_,op,_,write,_⟩ :=
    HayateRustUllbcVectors.executed top (source_mem (i := method) (j := 11) rfl) call kind done
  rw [assigned dst write]
  unfold HayateRustUllbcVectors.eval at op
  split at op <;> try contradiction
  split at op <;> cases op
  rfl

/-- The borrow prepared before evaluating the child is still a
    reference to the caller's own vector. -/
theorem reserved (safe : SafeDrop cleanup) (ran : block h cleanup method borrow mem s = some r) :
    r.heap (.localSlot 43) = ticket := by
  obtain ⟨cur,after,ran,called,last⟩ := completed ran
  let front := borrow.body.take 4
  let rest := borrow.body.drop 4
  have plan : borrow.body = front ++ rest := (List.take_append_drop ..).symm
  rw [plan,List.foldlM_append] at ran
  obtain ⟨mid,done,tail⟩ := Option.bind_eq_some_iff.mp ran
  have eq : front.foldlM step mem =
      some (replace (replace (replace (replace mem (.localSlot 29) .vacant)
        (.localSlot 42) .vacant) (.localSlot 43) .vacant) (.localSlot 43) ticket) := rfl
  rw [eq] at done
  have unchanged : after = cur := (Prod.mk.inj (Option.some.inj called)).1.symm
  rw [exit (d := 43) (e := borrow.exit) safe (by decide +kernel) last]
  rw [unchanged,body (d := 43) (steps := rest) (by decide +kernel) tail]
  cases done
  rfl
theorem computed
    (safe : SafeDrop cleanup)
    (ran : Run eval p orders read env cleanup fuel depth compute mem s = some r) :
    Produced read (r.heap (.localSlot 44)) := by
  have term : ∃ inv, compute.exit = .call inv 41 22 ∧ inv.dest.direct = some 44 := ⟨_,rfl,rfl⟩
  obtain ⟨inv,call,dst⟩ := term
  obtain ⟨_,_,done⟩ := entered ran call
  have site : primary (siteHooks method compute.number) = some ⟨1,0,80⟩ := rfl
  have body₀ : target method ⟨1,0,80⟩ = .body tableBlock.id := rfl
  obtain ⟨_,_,_,_,_,_,_,ret⟩ := at_site top
    (source_mem (i := method) (j := 40) rfl) call site body₀ done
  obtain ⟨msg,_,eq⟩ := HayateRustUllbcDigestReturns.returned safe
    (by decide +kernel) ret.frame
  rw [assigned dst ret.assigned,eq]
  exact ⟨msg,rfl⟩
def pushCall : Invocation :=
  ⟨.slot 42 1353,.direct 706 "alloc::vec::impl::push",
    [.move (.slot 43 27976),.move (.slot 44 1221)]⟩

theorem pushing (args : prepare mem pushCall = some (req,after)) :
    req.values = [mem (.localSlot 43),mem (.localSlot 44)] ∧
    after (.localSlot 19) = mem (.localSlot 19) := by
  refine ⟨?_,moved (inv := pushCall) (d := 19) (by decide +kernel) args⟩
  obtain ⟨_,_,current,fn,read⟩ := prepared args
  have eq : current = mem := (Prod.mk.inj (Option.some.inj fn)).2.symm
  subst current
  change takeAll mem [.move (.slot 43 27976),.move (.slot 44 1221)] = _ at read
  obtain ⟨v,m,vs,first,rest,values⟩ := HayateRustUllbcMove.cons read
  obtain ⟨u,_,_,second,last,next⟩ := HayateRustUllbcMove.cons rest
  have other : m (.localSlot 44) = mem (.localSlot 44) :=
    taking (test := .move (.slot 43 27976)) (d := 44) (by decide +kernel) first
  have nil := HayateRustUllbcMove.length last
  rw [values,next,← original (d := 43) (by rfl) first,
    ← original (d := 44) (by rfl) second,other,List.eq_nil_of_length_eq_zero nil]

theorem appended (ran : Run eval p orders read env cleanup fuel depth append mem s = some r)
    (acc : mem (.localSlot 19) = vector ds)
    (ptr : mem (.localSlot 43) = ticket)
    (hash : mem (.localSlot 44) = digest z) :
    r.heap (.localSlot 19) = vector (ds ++ [z]) ∧ ds.length + 1 < 2^64 := by
  have term : append.exit = .call pushCall 42 22 := rfl
  obtain ⟨cur,body₀,done⟩ := entered ran term
  obtain ⟨req,after,ans,changed,args,op,fx,wrote,_⟩ :=
    HayateRustUllbcVectors.executed top (source_mem (i := method) (j := 41) rfl)
      term (show raw pushCall.func = some (706,.push) from rfl) done
  obtain ⟨params,vec⟩ := pushing args
  have same (d : Nat) (ok : append.body.all (HayateRustUllbcSlotEffects.check d) = true) :
      cur (.localSlot d) = mem (.localSlot d) := body ok body₀
  rw [same 43 (by decide +kernel),ptr,same 44 (by decide +kernel),hash] at params
  rw [same 19 (by decide +kernel),acc] at vec
  rw [params,ticket] at op fx
  obtain ⟨xs,get,len,_⟩ := HayateRustUllbcVectors.push_iff.mp op
  obtain ⟨ys,old,fin,_⟩ := HayateRustUllbcVectors.pushing op fx
  have before : owner.load after = some (vector ds) := by
    change (after (.localSlot 19)).present = _
    rw [vec]; rfl
  cases Datum.vector.inj (Option.some.inj (before.symm.trans get))
  cases Datum.vector.inj (Option.some.inj (before.symm.trans old))
  rw [List.length_map] at len
  refine ⟨?_,len⟩
  rw [writing (d := 19) (p := pushCall.dest) (by decide +kernel) wrote,
    vector,List.map_append,List.map_singleton]
  exact present fin
/-- Moving the payload into an Ok constructor preserves the entire
    datum. This also applies to a vector with no elements. -/
theorem wrap {p : Place} {op : Operand} {decl : Nat}
    (dest : p.direct = some d) (slot : op.direct = some k)
    (ok : step mem (.assign p (.aggregate (.data decl (some 0)) [op])) = some out) :
    out (.localSlot d) = .data decl (some 0) [mem (.localSlot k)] := by
  rw [step,assign] at ok
  obtain ⟨⟨v,after⟩,compute,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,casted,wrote⟩ := Option.bind_eq_some_iff.mp ok
  cases casted
  rw [assigned dest wrote]
  rw [evaluate] at compute
  obtain ⟨⟨xs,_⟩,args,compute⟩ := Option.bind_eq_some_iff.mp compute
  obtain ⟨_,tag,eq⟩ := Option.bind_eq_some_iff.mp compute
  obtain ⟨v,_,_,read,last,rfl⟩ := HayateRustUllbcMove.cons args
  cases last
  cases tag
  cases eq
  rw [original slot read]

theorem finished (safe : SafeDrop cleanup)
    (ran : block h cleanup method pack mem s = some r) :
    r.heap (.localSlot 0) = .data 326 (some 0) [mem (.localSlot 19)] := by
  obtain ⟨cur,after,ran,called,last⟩ := completed ran
  let front := pack.body.take 6
  let rest := pack.body.drop 7
  let p := Place.slot 0 19293
  let op := Operand.move (.slot 57 4687)
  have plan : pack.body = front ++ .assign p (.aggregate (.data 326 (some 0)) [op]) :: rest := rfl
  rw [plan,List.foldlM_append] at ran
  obtain ⟨mid,first,ran⟩ := Option.bind_eq_some_iff.mp ran
  rw [List.foldlM_cons] at ran
  obtain ⟨later,move,tail⟩ := Option.bind_eq_some_iff.mp ran
  have slot : mid (.localSlot 57) = mem (.localSlot 19) :=
    HayateRustUllbcGuardMoves.followed (xs := front) (by decide +kernel) first
  have unchanged : after = cur := (Prod.mk.inj (Option.some.inj called)).1.symm
  rw [exit (d := 0) (e := pack.exit) safe (by decide +kernel) last,unchanged,
    body (d := 0) (steps := rest) (by decide +kernel) tail,
    wrap (d := 0) (k := 57) (by rfl) (by rfl) move,slot]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafBorrow

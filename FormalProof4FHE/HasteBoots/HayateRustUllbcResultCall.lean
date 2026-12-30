module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcResultLaws
public import FormalProof4FHE.HasteBoots.HayateRustUllbcResultSites

@[expose] public section
/-!
# The Result handler receives the evaluated arguments and cannot delegate the return tag
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcResultCall

open HayateRustSource (sourceBody siteHooks releaseLayout count resultImplementation ResultOp)
open HayateRustUllbc (BasicBlock Invocation Target Operand)
open HayateRustUllbcCall (Function Request Reply prepare)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcExit (checked success Dispose)
open HayateRustUllbcDriver (Handler Receipt invoke answer)
open HayateRustUllbcStack (Imports Child handler children)
open HayateRustUllbcResult
open HayateRustUllbcTargets (index)
open HayateRustUllbcInput (Input call)
open HayateRustUllbcProjection (regular)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcResultSites
open HayateRustUllbcStore (write replace root_eq)
open HayateRustUllbcMove (takeAll take)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n u : Nat} {bb : BasicBlock} {inv : Invocation}
    {req : Request} {mem after out : Heap} {s t : S} {ev : Option Receipt}
variable {op : ResultOp} {f : Payload} {lib : Imports S} {cleanup : Dispose}
    {fuel depth id : Nat}
theorem at_site (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) : checkedCall inv = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp verified.1 i (List.mem_range.mpr top)) bb hit
  rw [check,term] at h
  exact h
theorem identified (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (chosen : fn inv.func = some (id,op)) :
    inv.func = .direct id (name op) ∧ resultImplementation id = some op ∧
      index id = none ∧ (∃ x, call inv = some (.external x)) ∧
      releaseLayout.resultDecl (receiver op) = true ∧
      inv.dest.direct.isSome = true ∧ (inv.args.head?.bind Operand.direct).isSome = true := by
  have h := at_site top hit term
  simp only [checkedCall,chosen,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨path,lib⟩,ext⟩,src⟩,dst⟩,arg⟩ := h
  refine ⟨?_,?_,lib,?_,src,dst,arg⟩
  · cases e : inv.func <;> rw [e] at path chosen <;> try contradiction
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp chosen
    cases eq
    rw [← path]
    rfl
  · cases e : inv.func <;> rw [e] at chosen <;> try contradiction
    obtain ⟨_,some,eq⟩ := Option.map_eq_some_iff.mp chosen
    cases eq
    exact some
  cases e : call inv with
  | none => rw [e] at ext; contradiction
  | some x =>
    rw [e] at ext
    cases x <;> try contradiction
    exact ⟨_,rfl⟩
theorem prepared (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (chosen : fn inv.func = some (id,op))
    (args : prepare mem inv = some (req,after)) :
    req.func = .direct id ∧ takeAll mem inv.args = some (req.values,after) := by
  obtain ⟨_,_,current,got,took⟩ := HayateRustUllbcCall.prepared args
  rw [(identified top hit term chosen).1,HayateRustUllbcCall.resolve] at got
  exact ⟨(Prod.mk.inj (Option.some.inj got)).1.symm,
    (Prod.mk.inj (Option.some.inj got)).2.symm ▸ took⟩

theorem run (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (chosen : fn inv.func = some (id,op))
    (args : prepare mem inv = some (req,after)) :
    handler (imports f lib) cleanup fuel depth i bb.number s after req =
      (eval f id op after req.values).map fun v => (⟨v,[]⟩,s) := by
  have func := (prepared top hit term chosen args).1
  obtain ⟨_,selected,idx,_⟩ := identified top hit term chosen
  have ext : implementation i bb.number req.func = none := by rw [func]; exact idx
  simp only [HayateRustUllbcStack.foreign ext,imports,func,selected]
theorem assigned {p : HayateRustUllbc.Place} {v : Datum} (dst : p.direct = some d)
    (wrote : write mem p v = some out) : out (.localSlot d) = v := by
  cases p <;> try contradiction
  cases dst
  change some (replace mem (.localSlot d) v) = some out at wrote
  cases wrote
  exact root_eq _ _ _

theorem executed (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (chosen : fn inv.func = some (id,op))
    (dst : inv.dest.direct = some d)
    (ok : invoke (handler (imports f lib) cleanup fuel depth) i bb.number s mem inv =
      some (out,t,ev)) :
    ∃ req after, prepare mem inv = some (req,after) ∧
      eval f id op after req.values = some (out (.localSlot d)) ∧ t = s ∧
      ev = some ⟨after,req,⟨out (.localSlot d),[]⟩⟩ ∧
      write after inv.dest (out (.localSlot d)) = some out := by
  obtain ⟨_,_,_,⟨_,kind⟩,_⟩ := identified top hit term chosen
  rw [invoke] at ok
  obtain ⟨⟨req,after⟩,args,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨reply,u,event⟩,sent,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp only [answer,(HayateRustUllbcCall.prepared args).1,kind,Option.bind_eq_bind,
    Option.bind_some] at sent
  obtain ⟨⟨r,x⟩,got,eq⟩ := Option.bind_eq_some_iff.mp sent
  cases eq
  rw [run top hit term chosen args] at got
  obtain ⟨v,computed,eq⟩ := Option.map_eq_some_iff.mp got
  cases eq
  obtain ⟨value,valid,ok⟩ := Option.bind_eq_some_iff.mp ok
  have val : v = value := present valid
  subst value
  obtain ⟨changed,done,ok⟩ := Option.bind_eq_some_iff.mp ok
  change some after = some changed at done
  cases done
  obtain ⟨post,stored,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rw [assigned dst stored]
  exact ⟨req,after,args,computed,rfl,rfl,stored⟩
theorem first_arg (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (chosen : fn inv.func = some (id,op))
    (src : inv.args.head?.bind Operand.direct = some k)
    (args : prepare mem inv = some (req,after)) :
    ∃ xs, req.values = mem (.localSlot k) :: xs := by
  have took := (prepared top hit term chosen args).2
  cases a : inv.args <;> rw [a] at src took
  case nil => contradiction
  case cons x xs =>
    obtain ⟨v,_,vs,read,_,eq⟩ := HayateRustUllbcMove.cons took
    have observed := HayateRustUllbcMove.original read
    refine ⟨vs,?_⟩
    rw [eq]
    have same : (mem (.localSlot k)).present = some v := by
      cases x with
      | lit => contradiction
      | move p | copy p =>
        cases p <;> try contradiction
        cases src
        exact observed
    rw [present same]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcResultCall

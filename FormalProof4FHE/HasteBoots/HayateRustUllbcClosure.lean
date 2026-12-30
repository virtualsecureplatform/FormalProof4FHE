module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerAdapters

@[expose] public section
/-!
# Identify the moved closure and the exact heap shared by worker frames
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcClosure

open HayateRustSource (sourceBody siteHooks count resultImplementation workerImplementation
  workerRange workerResult workerProducer Producer releaseLayout)
open HayateRustUllbc (BasicBlock Invocation Target Operand)
open HayateRustUllbcCall (Request Reply Service Function prepare)
open HayateRustUllbcHeap (Datum Heap Address Root)
open HayateRustUllbcStore (replace)
open HayateRustUllbcStack (Child Imports Frame handler children)
open HayateRustUllbcExit (Dispose success)
open HayateRustUllbcLocalLibrary (Local library observer)
open HayateRustUllbcWorkerTargets (resolve)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcTargets (implementation)
open HayateRustMir (SiteRef)
open HayateRustUllbcWorkerInputs
open HayateRustUllbcResultSites (fn external)
open HayateRustUllbcInput (call)
open HayateRustUllbcProjection (Hook)
open HayateRustUllbcMove (take takeAll cons moved)
open HayateRustUllbcWorkerSites
open HayateRustUllbcLocalLibrary (replay restrict local_call)
open HayateRustUllbcCall (prepared)
open HayateRustUllbcResult (imports)
open HayateRustUllbcHeap (operand read address)
open HayateRustUllbcStore (write store)
open HayateRustUllbc (Place)
open HayateRustUllbcWorkerAdapters (direct)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d u n c fuel depth : Nat} {bb : BasicBlock} {inv : Invocation}
    {mem after out : Heap} {s t : S} {req : Request} {ans : Reply}
    {lib : Imports S} {cleanup : Dispose} {child : Child S} {ref job : SiteRef}
    {enumerated : Bool} {p : Local} {op : Producer}
variable {xs : List Datum}
variable {a : Plan} {f : Function} {l : Nat}
variable {x v : Datum} {m y z : Nat}
theorem transfer (ok : take mem (.move (.slot d n)) = some (x,after)) :
    mem (.localSlot d) = x ∧ after = replace mem (.localSlot d) .vacant := by
  have h : (mem (.localSlot d)).present = some x := HayateRustUllbcMove.original ok
  constructor
  · cases v : mem (.localSlot d) <;> rw [v] at h <;> cases h <;> rfl
  · change take mem (.move (.slot d n)) = some (x,after) at ok
    rw [take,HayateRustUllbcMove.original ok] at ok
    cases ok
    rfl

theorem pair (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (label : siteHooks i bb.number = .worker ref job) :
    ∃ x t y z, inv.args = [.move (.slot x t),.move (.slot y z)] ∧ x ≠ y := by
  have all := block top hit
  simp only [valid,term,label,Bool.and_eq_true] at all
  have h := all.1.1
  unfold movedPair at h
  split at h
  · rename_i x t y z eq
    exact ⟨x,t,y,z,eq,by simpa using h⟩
  · contradiction
theorem moved_both (args : prepare mem inv = some (req,after))
    (sel : resolve req.func = some (k,c,enumerated))
    (shape : inv.args = [.move (.slot d n),.move (.slot y z)]) (diff : d ≠ y) :
    req.values = [mem (.localSlot d),mem (.localSlot y)] ∧
    after = replace (replace mem (.localSlot d) .vacant) (.localSlot y) .vacant := by
  obtain ⟨_,_,cur,fn,read⟩ := prepared args
  have someDirect : ∃ id, req.func = .direct id := by
    cases e : req.func <;> rw [e] at sel <;> try contradiction
    exact ⟨_,rfl⟩
  obtain ⟨id,chosen⟩ := someDirect
  have h := direct args
  rw [chosen] at h
  have eq : cur = mem := by
    cases e : inv.func <;> rw [e] at h fn <;> try contradiction
    exact (Prod.mk.inj (Option.some.inj fn)).2.symm
  rw [eq,shape] at read
  obtain ⟨iter,middle,rest,first,tail,values⟩ := cons read
  obtain ⟨cl,last,xs,second,done,restEq⟩ := cons tail
  cases done
  obtain ⟨iterEq,rfl⟩ := transfer first
  obtain ⟨clEq,rfl⟩ := transfer second
  simp [values,restEq,← iterEq,← clEq,replace,Ne.symm diff]
theorem decoded (ok : plan after req c enumerated = some a) :
    ∃ operand ty iter fields,
      req.invocation.args = [operand,.move (.slot a.slot ty)] ∧
      after (.localSlot a.slot) = .vacant ∧
      req.values = [iter,a.closure] ∧ a.closure = .data c none fields ∧
      sequence after enumerated iter = some a.items := by
  unfold plan at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i _ hd slot ty orig _ empty _ iter decl fields movedVals same
  subst c
  obtain ⟨_,item,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact ⟨hd,ty,iter,fields,orig,empty,movedVals,rfl,item⟩
/-- A callback borrows exactly the old closure in the heap with
    only the iterator consumed. No new slot or pointer is guessed. -/
theorem restored (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (label : siteHooks i bb.number = .worker ref job)
    (args : prepare mem inv = some (req,after))
    (sel : resolve req.func = some (k,c,enumerated))
    (ok : plan after req c enumerated = some a) :
    ∃ d n ty, inv.args = [.move (.slot d n),.move (.slot a.slot ty)] ∧ d ≠ a.slot ∧
      a.closure = mem (.localSlot a.slot) ∧
      a.heap after = replace mem (.localSlot d) .vacant ∧
      sequence after enumerated (mem (.localSlot d)) = some a.items := by
  obtain ⟨x,n,y,z,shape,diff⟩ := pair top hit term label
  obtain ⟨vals,memEq⟩ := moved_both args sel shape diff
  obtain ⟨op,ty,iter,_,orig,_,values,_,seq⟩ := decoded ok
  rw [(prepared args).1,shape] at orig
  rw [vals] at values
  obtain ⟨rfl,h⟩ := List.cons.inj values
  have hcl := (List.cons.inj h).1
  obtain ⟨_,tail⟩ := List.cons.inj orig
  obtain ⟨rfl,rfl⟩ := Place.slot.inj (Operand.move.inj (List.cons.inj tail).1)
  refine ⟨x,n,_,shape,diff,hcl.symm,?_,seq⟩
  funext r
  by_cases hit : r = .localSlot a.slot
  · subst r
    rw [receiver,hcl.symm]
    simp [replace,Ne.symm diff]
  rw [other _ _ _ hit,memEq]
  simp [replace,hit]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcClosure

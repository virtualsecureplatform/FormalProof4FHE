module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcVectors
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSliceSync

@[expose] public section
/-!
# Relate mutable slice effects to writes of the underlying vector
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcVectorWrites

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
open HayateRustUllbcEffects (apply Path follow destination)
open HayateRustUllbcVectors (borrowed_iff borrowed)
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
variable {before : Heap} {path : Path} {args ys : List Datum} {root : HayateRustUllbcHeap.Root}
theorem slice_store (read : a.load mem = some (.vector xs)) :
    store mem (.slice a n) (.array ys) = some post ↔
      ys.length = n ∧ n ≤ xs.length ∧ store mem a (.vector (ys ++ xs.drop n)) = some post := by
  simp only [store,read,Option.bind_eq_bind,Option.bind_some]
  split
  · rename_i h
    exact ⟨fun eq => ⟨h.1,h.2,eq⟩,fun ok => ok.2.2⟩
  · rename_i h
    exact ⟨fun eq => by contradiction,fun ok => (h ⟨ok.1,ok.2.1⟩).elim⟩

/-- The original argument path selects the slice. Its backing container
    is read from the current heap, including earlier writes in this reply. -/
theorem slice_update (arg : follow before args path = some (.pointer a (some n)))
    (read : a.load mem = some (.vector xs)) :
    apply before args mem (.update path (.array ys)) = some post ↔
      ys.length = n ∧ n ≤ xs.length ∧ store mem a (.vector (ys ++ xs.drop n)) = some post := by
  rw [apply,destination,arg]
  exact slice_store read

theorem writes (arg : follow before args path = some (.pointer a (some n)))
    (read : a.load mem = some (.vector xs))
    (ok : apply before args mem (.update path (.array ys)) = some post) :
    ys.length = n ∧ n ≤ xs.length ∧
      a.load post = some (.vector (ys ++ xs.drop n)) ∧
      (Address.slice a n).load post = some (.array ys) := by
  obtain ⟨len,size,edit⟩ := (slice_update arg read).mp ok
  exact ⟨len,size,load_store edit,load_store ((slice_store read).mpr ⟨len,size,edit⟩)⟩

theorem whole (got : borrowed mem a = some ans) (arg : follow before args path = some ans.value) :
    apply before args mem (.update path (.array ys)) = some post ↔
      ans.value.metadata = some ys.length ∧ store mem a (.vector ys) = some post := by
  obtain ⟨xs,read,_,rfl⟩ := borrowed_iff.mp got
  rw [slice_update arg read]
  simp [Datum.metadata,eq_comm]

/-- In sample_indices the transcript receives a label and an output
    slice in argument two. Every requested buffer of the original
    length can be written back to its local vector. -/
theorem buffer {receiver label : Datum} {d : Nat}
    (read : mem (.localSlot d) = .vector xs) (size : ys.length = xs.length)
    (got : HayateRustUllbcVectors.eval mem .derefMut [.pointer (.root (.localSlot d)) none] = some ans) :
    effects mem [receiver,label,ans.value] [.update (.arg 2) (.array ys)] =
      some (replace mem (.localSlot d) (.vector ys)) := by
  rw [HayateRustUllbcVectors.eval] at got
  obtain ⟨zs,loaded,_,rfl⟩ := borrowed_iff.mp got
  rw [Address.load,read] at loaded
  cases loaded
  change (store mem (.slice (.root (.localSlot d)) xs.length) (.array ys)).bind
    (fun h => some h) = _
  have base : Address.load mem (.root (.localSlot d)) = some (.vector xs) := by
    rw [Address.load,read]
    rfl
  have edit : store mem (.slice (.root (.localSlot d)) xs.length) (.array ys) =
      some (replace mem (.localSlot d) (.vector ys)) := by
    apply (slice_store base).mpr
    refine ⟨size,Nat.le_refl _,?_⟩
    rw [List.drop_length,List.append_nil]
    rfl
  rw [edit]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcVectorWrites

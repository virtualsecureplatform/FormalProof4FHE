module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableVerified

@[expose] public section
/-!
# Execute shared slice emptiness tests from pointer metadata
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSliceServices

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
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcDriver (Handler Receipt invoke answer)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write store load_store replace)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d u : Nat} {bb : BasicBlock} {inv : Invocation}

variable {S : Type} {x : Datum} {a : Address} {mem after post out : Heap}
    {xs vs : List Datum} {ans : Reply} {req : Request} {n fuel depth : Nat}
    {cleanup : Dispose} {lib : Imports S} {p : Local} {s t : S} {ev : Option Receipt}
    {orders : Order S} {env : Handler S}
variable {eval : Eval}
def identify (d : Nat) : Bool :=
  [713,1219,1669,1955,2460,2683,3083].contains d

def raw : Target → Option Nat
  | .direct d _ => if identify d then some d else none
  | _ => none

def name := "core::slice::impl::is_empty"

def valid (i : Nat) (b : BasicBlock) : Bool :=
  match b.exit with
  | .call inv .. =>
    match raw inv.func with
    | none => inv.func.path != name
    | some decl =>
      (primary (siteHooks i b.number)).isNone && (resultImplementation decl).isNone &&
      (workerProducer decl).isNone && (vectorImplementation decl).isNone &&
      (HayateRustUllbcTableServices.identify decl).isNone && external (call inv) &&
      inv.func.path == name && inv.args.length == 1 && inv.dest.ty == releaseLayout.boolean
  | _ => true

def sites :=
  (List.range count).flatMap fun i => (sourceBody i).blocks.filterMap fun b =>
    match b.exit with
    | .call inv .. => (raw inv.func).map fun decl => (i,b.number,decl)
    | _ => none

set_option maxHeartbeats 680000000 in
set_option maxRecDepth 180000 in
theorem verified :
    (List.range count).all (fun i => (sourceBody i).blocks.all (valid i)) = true ∧
    sites.length = 19 := by
  decide +kernel

theorem at_site (top : i < count) (hit : bb ∈ (sourceBody i).blocks) :
    valid i bb = true :=
  List.all_eq_true.mp (List.all_eq_true.mp verified.1 i (List.mem_range.mpr top)) bb hit

theorem covered (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (known : inv.func.path = name) :
    ∃ decl, raw inv.func = some decl := by
  have h := at_site top hit
  rw [valid,term] at h
  cases sel : raw inv.func with
  | none => simp [sel,known] at h
  | some decl => exact ⟨_,rfl⟩

theorem identified (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (sel : raw inv.func = some d) :
    inv.func = .direct d name ∧ identify d = true ∧
    primary (siteHooks i bb.number) = none ∧ resultImplementation d = none ∧
    workerProducer d = none ∧ vectorImplementation d = none ∧
    HayateRustUllbcTableServices.identify d = none ∧ external (call inv) = true ∧
    inv.args.length = 1 ∧ inv.dest.ty = releaseLayout.boolean := by
  have h := at_site top hit
  simp only [valid,term,sel,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨quiet,plain⟩,notWorker⟩,vec⟩,table⟩,ext⟩,path⟩,num⟩,dest⟩ := h
  cases e : inv.func <;> rw [e] at path sel <;> try contradiction
  rw [raw] at sel
  split at sel
  · rename_i known
    cases sel
    exact ⟨by rw [← path]; rfl,known,quiet,plain,notWorker,vec,table,ext,num,dest⟩
  · contradiction
/-- Shared slice metadata is fixed by the borrow. This call reads no
    element and has no write, even when the slice is empty. -/
def empty : List Datum → Option Reply
  | [.pointer _ (some n)] => some ⟨.bits (n == 0).toNat,[]⟩
  | _ => none

def install (p : Local) : Local :=
  { p with functions := fun i j mem req =>
    match req.func with
    | .direct d =>
      if identify d then empty req.values else p.functions i j mem req
    | _ => p.functions i j mem req }

theorem run (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (sel : raw inv.func = some d)
    (moved : prepare mem inv = some (req,after)) :
    handler (library (producing (helpers eval (install p))) lib) cleanup fuel depth
      i bb.number s after req = (empty req.values).map (fun reply => (reply,s)) := by
  obtain ⟨fn,found,off,plain,worker,vec,table,_⟩ := identified top hit term sel
  obtain ⟨_,_,_,got,_⟩ := HayateRustUllbcCall.prepared moved
  rw [fn,HayateRustUllbcCall.resolve] at got
  have func := (Prod.mk.inj (Option.some.inj got)).1.symm
  rw [local_call top hit off term moved]
  simp only [replay,producing,helpers,HayateRustUllbcVectors.install,
    HayateRustUllbcTableServices.install,install,func,plain,worker,vec,table,found,ite_true]

theorem reading (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (sel : raw inv.func = some d)
    (moved : prepare mem inv = some (req,after)) (arg : req.values = [.pointer a (some n)]) :
    answer (handler (libraryFor (helpers eval (install p)) orders env) cleanup fuel depth)
      i bb.number s after req = some (⟨.bits (n == 0).toNat,[]⟩,s,
        some ⟨after,req,⟨.bits (n == 0).toNat,[]⟩⟩) := by
  obtain ⟨_,_,_,_,_,_,_,ext,_⟩ := identified top hit term sel
  rw [answer,(HayateRustUllbcCall.prepared moved).1]
  cases h : call inv with
  | none => rw [h] at ext; contradiction
  | some val =>
    rw [h] at ext
    cases val <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_some,libraryFor,run top hit term sel moved,arg]
    rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSliceServices

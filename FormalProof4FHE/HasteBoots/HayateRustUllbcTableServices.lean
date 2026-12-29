module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcHashCall

@[expose] public section
/-!
# Identify and execute the two local helpers in table_hashes
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableServices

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
inductive Op where
  | countCheck | joinBlocks
  deriving DecidableEq

def identify : Nat → Option Op
  | 3338 => some .countCheck
  | 3339 => some .joinBlocks
  | _ => none

def raw : Target → Option (Nat × Op)
  | .direct d _ => (identify d).map (fun op => (d,op))
  | _ => none

def name : Op → String
  | .countCheck => "pcs::whir::check_table_counts"
  | .joinBlocks => "pcs::whir::join_table_blocks"

def arity : Op → Nat
  | .countCheck => 4
  | .joinBlocks => 7

def supported (inv : Invocation) : Bool :=
  inv.func.path == name .countCheck || inv.func.path == name .joinBlocks

def valid (i : Nat) (b : BasicBlock) : Bool :=
  match b.exit with
  | .call inv .. =>
    match raw inv.func with
    | none => !supported inv
    | some (decl,op) =>
      (primary (siteHooks i b.number)).isNone && (resultImplementation decl).isNone &&
      (workerProducer decl).isNone && external (call inv) &&
      inv.func.path == name op && inv.args.length == arity op &&
      (vectorImplementation decl).isNone
  | _ => true

def sites :=
  (List.range count).flatMap fun i => (sourceBody i).blocks.filterMap fun b =>
    match b.exit with
    | .call inv .. => (raw inv.func).map fun (_,op) => (i,b.number,op)
    | _ => none

set_option maxHeartbeats 680000000 in
set_option maxRecDepth 180000 in
theorem verified :
    (List.range count).all (fun i => (sourceBody i).blocks.all (valid i)) = true ∧
    sites = [(HayateRustSource.tableLeaves.id,2,.countCheck),
      (HayateRustSource.tableLeaves.id,25,.joinBlocks)] := by
  decide +kernel

variable {op : Op}

theorem at_site (top : i < count) (hit : bb ∈ (sourceBody i).blocks) :
    valid i bb = true :=
  List.all_eq_true.mp (List.all_eq_true.mp verified.1 i (List.mem_range.mpr top)) bb hit

theorem covered (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (known : supported inv = true) :
    ∃ decl op, raw inv.func = some (decl,op) := by
  have h := at_site top hit
  rw [valid,term] at h
  cases sel : raw inv.func with
  | none => simp [sel,known] at h
  | some pair => exact ⟨_,_,rfl⟩

theorem identified (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (sel : raw inv.func = some (d,op)) :
    inv.func = .direct d (name op) ∧ identify d = some op ∧
    primary (siteHooks i bb.number) = none ∧ resultImplementation d = none ∧
    workerProducer d = none ∧ external (call inv) = true ∧ inv.args.length = arity op ∧
    vectorImplementation d = none := by
  have h := at_site top hit
  simp only [valid,term,sel,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨quiet,plain⟩,notWorker⟩,ext⟩,path⟩,num⟩,vec⟩ := h
  cases e : inv.func <;> rw [e] at path sel <;> try contradiction
  obtain ⟨_,opEq,eq⟩ := Option.map_eq_some_iff.mp sel
  cases eq
  exact ⟨by rw [← path]; rfl,opEq,quiet,plain,notWorker,ext,num,vec⟩
abbrev Eval := Heap → Op → List Datum → Option Reply

variable {eval : Eval}

def install (eval : Eval) (p : Local) : Local :=
  { p with functions := fun i j mem req =>
    match req.func with
    | .direct d =>
      match identify d with
      | some op => eval mem op req.values
      | none => p.functions i j mem req
    | _ => p.functions i j mem req }

def helpers (eval : Eval) (p : Local) : Local :=
  HayateRustUllbcVectors.install (install eval p)

theorem run (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (sel : raw inv.func = some (d,op))
    (moved : prepare mem inv = some (req,after)) :
    handler (library (producing (helpers eval p)) lib) cleanup fuel depth i bb.number s after req =
      (eval after op req.values).map (fun reply => (reply,s)) := by
  obtain ⟨fn,found,off,plain,worker,_,vec⟩ := identified top hit term sel
  obtain ⟨_,_,_,got,_⟩ := HayateRustUllbcCall.prepared moved
  rw [fn,HayateRustUllbcCall.resolve] at got
  have func := (Prod.mk.inj (Option.some.inj got)).1.symm
  rw [local_call top hit off term moved]
  simp only [replay,producing,helpers,HayateRustUllbcVectors.install,install,
    func,plain,worker,vec,found]

theorem answered (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (sel : raw inv.func = some (d,op))
    (moved : prepare mem inv = some (req,after)) :
    answer (handler (libraryFor (helpers eval p) orders env) cleanup fuel depth) i bb.number s after req =
      (eval after op req.values).map (fun r => (r,s,some ⟨after,req,r⟩)) := by
  obtain ⟨_,_,_,_,_,ext,_,_⟩ := identified top hit term sel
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
    (ok : invoke (handler (libraryFor (helpers eval p) orders env) cleanup fuel depth)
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
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableServices

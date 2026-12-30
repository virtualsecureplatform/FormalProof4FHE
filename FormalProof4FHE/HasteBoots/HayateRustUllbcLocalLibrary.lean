module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLocalReceipt

@[expose] public section
/-!
# Separate stateful protocol requests from local computations in the Rust stack
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLocalLibrary

open HayateRustSource (sourceBody siteHooks count ResultOp resultImplementation)
open HayateRustUllbc (BasicBlock Invocation Target End)
open HayateRustUllbcCall (Request Reply Service prepare)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcDriver (Handler Receipt Matches invoke answer Next block)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcStack (Child Imports handler children)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcResult (Payload imports eval)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcReceipt (Account)
open HayateRustMir (SiteRef)
open HayateRustUllbcLocalReceipt (entered)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k u fuel depth : Nat} {bb : BasicBlock} {inv : Invocation}
    {mem after out : Heap} {s t : S} {ev : Option Receipt} {req : Request} {ans : Reply}
    {lib : Imports S} {cleanup : Dispose} {child : Child S} {ph : Payload}
    {h : Handler S} {step : Next S} {r : Receipt} {e : End} {ref : SiteRef}
/-- The Rust helpers use only the evaluated request and its heap.
    They may perform the permitted writes through that request. -/
structure Local where
  payload : Payload
  functions : Nat → Nat → Service

variable {p : Local} {α : Type} {visible : Nat → Nat → List α → Service} {seen : List α}
def restrict (p : Local) (tracked : Imports S) : Imports S := fun child i j s mem req =>
  match primary (siteHooks i j) with
  | none => (p.functions i j mem req).map fun r => (r,s)
  | some _ => tracked child i j s mem req

def library (p : Local) (tracked : Imports S) : Imports S :=
  imports p.payload (restrict p tracked)

/-- Replay an unmonitored invocation with only its evaluated request,
    source location and heap. No protocol replies or handler state. -/
def replay (p : Local) (i j : Nat) : Service := fun mem req =>
  match req.func with
  | .direct id =>
    match resultImplementation id with
    | some op => (eval p.payload id op mem req.values).map (fun v => ⟨v,[]⟩)
    | none => p.functions i j mem req
  | _ => p.functions i j mem req

def observer (p : Local) (visible : Nat → Nat → List α → Service) (i j : Nat)
    (seen : List α) : Service :=
  match primary (siteHooks i j) with
  | none => replay p i j
  | some _ => visible i j seen
theorem reply (off : primary (siteHooks i j) = none) :
    library p lib child i j s mem req =
      (replay p i j mem req).map (fun r => (r,s)) := by
  cases fn : req.func <;> simp only [library,imports,fn,restrict,off,replay]
  rename_i id
  cases op : resultImplementation id <;> simp only [Option.map_map,Function.comp_def]

theorem local_call (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (off : primary (siteHooks i bb.number) = none)
    (term : bb.exit = .call inv j u) (moved : prepare mem inv = some (req,after)) :
    handler (library p lib) cleanup fuel depth i bb.number s after req =
      (replay p i bb.number after req).map (fun r => (r,s)) := by
  have ext : implementation i bb.number req.func = none := by
    rw [HayateRustUllbcTargets.resolved _ _ moved,
      (HayateRustUllbcCallees.at_call top hit term).2.1,off]
    rfl
  rw [HayateRustUllbcStack.foreign ext,reply off]
theorem quiet (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (off : primary (siteHooks i bb.number) = none)
    (ran : block (handler (library p lib) cleanup fuel depth) cleanup i bb mem s = some step) :
    step.state = s ∧ Matches (replay p i bb.number) step.receipt := by
  have charged := HayateRustUllbcReplay.charged ran
  cases used : step.receipt with
  | none =>
    rw [used] at charged
    exact ⟨charged,fun _ eq => by contradiction⟩
  | some r =>
    obtain ⟨_,_,_,_,term,moved,done⟩ := entered ran used
    rw [local_call top hit off term moved] at done
    obtain ⟨v,read,eq⟩ := Option.map_eq_some_iff.mp done
    have both := Prod.mk.inj eq
    refine ⟨both.2.symm,?_⟩
    rintro r' eq'
    cases eq'
    exact read.trans (congrArg some both.1)

theorem matches_iff (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (ran : block (handler (library p lib) cleanup fuel depth) cleanup i bb mem s = some step) :
    Matches (observer p visible i bb.number seen) step.receipt ↔
    ∀ ref, primary (siteHooks i bb.number) = some ref →
      Matches (visible i bb.number seen) step.receipt := by
  rw [observer]
  cases h : primary (siteHooks i bb.number) with
  | none => exact ⟨fun _ _ eq => by contradiction,fun _ => (quiet top hit h ran).2⟩
  | some ref => exact ⟨fun got _ _ => got,fun h => h ref rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLocalLibrary

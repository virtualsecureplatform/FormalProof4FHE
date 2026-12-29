module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathResult
public import FormalProof4FHE.HasteBoots.HayateRustSource.UllbcHashes

@[expose] public section
/-!
# Separate the SHAKE256 and BLAKE3 methods at every extracted call site
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcHashSites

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
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d u n : Nat} {f : HashFamily} {op : HashOp} {bb : BasicBlock}
    {inv : Invocation} {req : Request} {ans : Reply} {mem after post : Heap}
def raw : Target → Option (Nat × HashFamily × HashOp)
  | .direct decl _ => (hashImplementation decl).map fun kind => (decl,kind)
  | _ => none

def name : HashOp → String
  | .new => "pcs::utils::hash::Hash::new"
  | .update => "pcs::utils::hash::impl::update_hash_value"
  | .reset => "pcs::utils::hash::impl::output_reset"

def arity : HashOp → Nat
  | .new => 0
  | .update => 2
  | .reset => 1

def visit : Hook → Bool
  | .visit _ => true
  | _ => false

def check (i : Nat) (bb : BasicBlock) :=
  match bb.exit with
  | .call inv .. =>
    match raw inv.func with
    | some (d,_,op) =>
      hashing inv.func && visit (siteHooks i bb.number) && external (call inv) &&
      (index d).isNone && (resultImplementation d).isNone && (workerImplementation d).isNone &&
      inv.func.path == name op && inv.args.length == arity op
    | none => !hashing inv.func
  | _ => true

def calls :=
  (List.range count).flatMap fun i => (sourceBody i).blocks.filterMap fun bb =>
    match bb.exit with
    | .call inv .. => (raw inv.func).map fun (_,f,op) => (i,f,op)
    | _ => none

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 168000 in
theorem verified :
    (List.range count).all (fun i => (sourceBody i).blocks.all (check i)) = true ∧
    calls.length = 65 ∧ (calls.filter fun (_,f,_) => f == .blake) =
      [(HayateRustSource.profileHash.id,.blake,.new),
       (HayateRustSource.profileHash.id,.blake,.update),
       (HayateRustSource.profileHash.id,.blake,.reset)] ∧
    calls.countP (fun (_,f,op) => f == .shake && op == .reset) = 15 := by decide +kernel
theorem at_site (top : i < count) (hit : bb ∈ (sourceBody i).blocks) :
    check i bb = true :=
  List.all_eq_true.mp (List.all_eq_true.mp verified.1 i (List.mem_range.mpr top)) bb hit

theorem covered (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (known : hashing inv.func = true) :
    ∃ d f op, raw inv.func = some (d,f,op) := by
  have h := at_site top hit
  rw [check,term] at h
  cases sel : raw inv.func with
  | none => simp [sel,known] at h
  | some pair => exact ⟨_,_,_,rfl⟩

theorem identified (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (sel : raw inv.func = some (d,f,op)) :
    inv.func = .direct d (name op) ∧ hashImplementation d = some (f,op) ∧
      hashing inv.func = true ∧ (∃ ref, primary (siteHooks i bb.number) = some ref) ∧
      external (call inv) = true ∧ index d = none ∧
      workerImplementation d = none ∧ inv.args.length = arity op := by
  have h := at_site top hit
  simp only [check,term,sel,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hash,site⟩,ext⟩,idx⟩,_⟩,notWorker⟩,path⟩,num⟩ := h
  have onSite : ∃ ref, primary (siteHooks i bb.number) = some ref := by
    cases e : siteHooks i bb.number <;> rw [e] at site <;> try contradiction
    exact ⟨_,rfl⟩
  cases e : inv.func <;> rw [e] at path sel hash <;> try contradiction
  obtain ⟨_,opEq,eq⟩ := Option.map_eq_some_iff.mp sel
  cases eq
  exact ⟨by rw [← path]; rfl,opEq,hash,onSite,ext,idx,notWorker,num⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcHashSites

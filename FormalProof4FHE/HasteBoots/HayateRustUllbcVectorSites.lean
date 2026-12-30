module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUnitFrames
public import FormalProof4FHE.HasteBoots.HayateRustSource.UllbcVectors

@[expose] public section
/-!
# Check the Vec declarations against every unmonitored release call
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcVectorSites

open HayateRustSource (sourceBody siteHooks releaseLayout count resultImplementation
  workerProducer vectorImplementation VecOp)
open HayateRustUllbc (BasicBlock Invocation Target Operand)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcHeap (Datum Address Heap)
open HayateRustUllbcInput (call usize)
open HayateRustUllbcResultSites (external)
open HayateRustUllbcCallSites (primary)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d u : Nat} {bb : BasicBlock} {inv : Invocation} {op : VecOp}
def raw : Target → Option (Nat × VecOp)
  | .direct d _ => (vectorImplementation d).map (fun op => (d,op))
  | _ => none

def name : VecOp → String
  | .deref => "alloc::vec::impl::deref"
  | .derefMut => "alloc::vec::impl::deref_mut"
  | .asSlice => "alloc::vec::impl::as_slice"
  | .index => "alloc::vec::impl::index"
  | .indexMut => "alloc::vec::impl::index_mut"
  | .new => "alloc::vec::impl::new"
  | .withCapacity => "alloc::vec::impl::with_capacity"
  | .push => "alloc::vec::impl::push"
  | .reserve => "alloc::vec::impl::reserve"
  | .clear => "alloc::vec::impl::clear"

def arity : VecOp → Nat
  | .new => 0
  | .index | .indexMut | .push | .reserve => 2
  | _ => 1

def wordIndex (inv : Invocation) : Bool :=
  (inv.args[1]?.map Operand.ty) == some usize

/-- Range indexing returns a subslice. Only usize indexing returns a reference to T. -/
def supported (inv : Invocation) : Bool :=
  let path := inv.func.path
  path == name .deref || path == name .derefMut || path == name .asSlice ||
    ((path == name .index || path == name .indexMut) && wordIndex inv) ||
    path == name .new || path == name .withCapacity || path == name .push ||
    path == name .reserve || path == name .clear

def valid (i : Nat) (b : BasicBlock) : Bool :=
  match b.exit with
  | .call inv .. =>
    match raw inv.func with
    | none => !supported inv
    | some (decl,op) =>
      (primary (siteHooks i b.number)).isNone && (resultImplementation decl).isNone &&
      (workerProducer decl).isNone && external (call inv) &&
      inv.func.path == name op && inv.args.length == arity op && supported inv
  | _ => true

def sites :=
  (List.range count).flatMap fun i => (sourceBody i).blocks.filterMap fun b =>
    match b.exit with
    | .call inv .. => raw inv.func
    | _ => none

set_option maxHeartbeats 680000000 in
set_option maxRecDepth 180000 in
theorem verified :
    (List.range count).all (fun i => (sourceBody i).blocks.all (valid i)) = true ∧
    sites.length = 1114 ∧
    (sites.filter fun (_,op) => op == .deref).length = 714 ∧
    (sites.filter fun (_,op) => op == .index || op == .indexMut).length = 200 := by
  decide +kernel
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
    inv.func = .direct d (name op) ∧ vectorImplementation d = some op ∧
    primary (siteHooks i bb.number) = none ∧ resultImplementation d = none ∧
    workerProducer d = none ∧ external (call inv) = true ∧ inv.args.length = arity op := by
  have h := at_site top hit
  simp only [valid,term,sel,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨quiet,plain⟩,notWorker⟩,ext⟩,path⟩,num⟩,_⟩ := h
  cases e : inv.func <;> rw [e] at path sel <;> try contradiction
  obtain ⟨_,opEq,eq⟩ := Option.map_eq_some_iff.mp sel
  cases eq
  exact ⟨by rw [← path]; rfl,opEq,quiet,plain,notWorker,ext,num⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcVectorSites

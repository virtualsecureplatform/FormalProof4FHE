module
public import FormalProof4FHE.HasteBoots.HayateRustSupportGraph

@[expose] public section
/-!
# Match local helper routes to every normal release call site
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSupportSites

open HayateRustMir HayateRustSource HayateRustSource.Support
open HayateRustSupportGraph (inGraph reserved Walk imports)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k b : Nat} {bb : Block} {fn : Callee} {names : List String} {r : Route}
/-- The projection labels three hash instances and an extension
    comparison by type. The graph uses the unadorned Rust paths. -/
def underlying (name : String) :=
  if name == "core::cmp::PartialEq::ne<GoldilocksExtension6>" then "core::cmp::PartialEq::ne"
  else if name == "pcs::utils::hash::Hash::new<Blake3Hash>" then "pcs::utils::hash::Hash::new"
  else if name == "pcs::utils::hash::impl::update_hash_value<Blake3Hash>" then
    "pcs::utils::hash::impl::update_hash_value"
  else if name == "pcs::utils::hash::impl::output_reset<Blake3Hash>" then
    "pcs::utils::hash::impl::output_reset"
  else name

def tracked (i : Nat) (ref : SiteRef) : Option (List String) :=
  match ((methods i).sites ref.letter).target with
  | .body _ => none
  | .foreign name =>
    if reserved.contains (underlying name) ||
        name == "rayon::iter::ParallelIterator::try_for_each" then none
    else some [underlying name]

/-- Identify every call erased into a local instruction, as well as
    monitored calls with local helper semantics. Only the unconstrained
    assignment lacks a projected name. -/
def required (i : Nat) : Callee → Option (List String)
  | .other => some []
  | .unwrap _ => some ["core::result::impl::expect","core::result::impl::unwrap"]
  | .residual => some ["core::result::impl::from_residual"]
  | .branch _ => some ["core::result::impl::branch"]
  | .map _ => some ["core::result::impl::map","core::result::impl::map_err",
      "core::result::impl::inspect"]
  | .visit ref | .result ref | .expectFalse ref | .expectTrue ref | .parallel ref _ =>
    tracked i ref

def request (i : Nat) (bb : Block) : Option (Nat × List String) :=
  match bb.endOp with
  | .invoke _ fn _ => (required i fn).map (bb.number,·)
  | .drop _ => some (bb.number,[])
  | _ => none

def accepts (names : List String) (r : Route) :=
  inGraph r.target && r.callbacks.all inGraph &&
    (names.isEmpty || (graph[r.target]?).any (fun d => names.contains d.symbol))

def align : List (Nat × List String) → List Route → Bool
  | [],[] => true
  | (b,names)::more,r::rs => b == r.number && accepts names r && align more rs
  | _,_ => false

def checkMethod (i : Nat) :=
  align ((methods i).blocks.filterMap (request i)) (roots i)

set_option maxHeartbeats 450000000 in
set_option maxRecDepth 76000 in
theorem verified : (List.range count).all checkMethod = true := by
  decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustSupportSites

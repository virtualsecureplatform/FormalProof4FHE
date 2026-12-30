module
public import FormalProof4FHE.HasteBoots.HayateRustSupportDispatch

@[expose] public section
/-!
# Exact body availability at every monitored external call
-/
namespace FormalProof4FHE.HasteBoots.HayateRustExternalBodies

open HayateRustMir HayateRustSource
open HayateRustSource.External (Link atBlock)
open HayateRustSupportDispatch (worker)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i : Nat} {bb : Block} {entry : Link}
/-- The seven names for which a monitored call has no ULLBC body.
    The disabled BEEP operation and the fallback digest are included. -/
def boundaries : List String :=
  ["core::cmp::PartialEq::ne","core::cmp::impls::impl::ne",
   "algebra::goldilocks::impl::eq","core::cmp::PartialEq::ne<GoldilocksExtension6>",
   worker,"core::slice::impl::len","digest::digest::impl::digest"]

def checkBody (entry : Link) :=
  entry.decl.digest.isNone == boundaries.contains entry.decl.symbol

set_option maxHeartbeats 170000000 in
set_option maxRecDepth 64000 in
theorem verified : (List.range count).all (fun i =>
    (methods i).blocks.all (fun b => (atBlock i b.number).all checkBody)) = true :=
  by decide +kernel

theorem missing_iff (top : i < count) (mem : bb ∈ (methods i).blocks)
    (link : atBlock i bb.number = some entry) :
    entry.decl.digest = none ↔ entry.decl.symbol ∈ boundaries := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp verified i
    (List.mem_range.mpr top)) _ mem
  rw [link] at ok
  have eq := beq_iff_eq.mp (show checkBody entry = true from ok)
  rw [← Option.isNone_iff_eq_none,← List.contains_iff_mem,eq]
end
end FormalProof4FHE.HasteBoots.HayateRustExternalBodies

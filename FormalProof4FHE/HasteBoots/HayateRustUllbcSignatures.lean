module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcCall

@[expose] public section
/-!
# Check direct call destinations and supported local operation signatures
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSignatures

open HayateRustUllbc HayateRustSource
open HayateRustUllbcInput (call)
open HayateRustUllbcInventory (builtin external)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i d u : Nat} {inv : Invocation} {bb : BasicBlock}
def calls := (List.range count).flatMap fun i =>
  (sourceBody i).blocks.filterMap fun bb => match bb.exit with
    | .call inv .. => some inv
    | _ => none

def supported (inv : Invocation) : Bool := inv.dest.direct.isSome && (call inv).isSome

def census :=
  let selected := calls.map call
  (calls.length,selected.countP builtin,selected.countP external)

set_option maxHeartbeats 430000000 in
set_option maxRecDepth 150000 in
theorem verified : calls.all supported = true ∧ census = (4793,386,4407) := by decide +kernel

theorem covered (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv d u) :
    ∃ slot op, inv.dest.direct = some slot ∧ call inv = some op := by
  have mem : inv ∈ calls :=
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr top,List.mem_filterMap.mpr
      ⟨bb,hit,by simp only [term]⟩⟩
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified.1 inv mem)
  obtain ⟨slot,dst⟩ := Option.isSome_iff_exists.mp h.1
  obtain ⟨op,kind⟩ := Option.isSome_iff_exists.mp h.2
  exact ⟨slot,op,dst,kind⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSignatures

module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeCalls

@[expose] public section
/-! A total source execution for every supported subtransform.
Recursion is bounded by the log length. The bound suffices on both
runtime feature paths without assuming that either child returns. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

namespace Node
open NativeGoldNtt (stage breadth depthFirst)
variable (s : Node) (r : ℕ) (x : Row)

variable (wide : Bool)

theorem execute (k : ℕ) (h : s.Valid) (enough : s.log < k) :
    s.returns x wide (descend wide k) := by
  induction k generalizing s x with
  | zero => omega
  | succ k ih =>
    let child := descend wide k
    have done : s.atDepth x wide child 6 := by
      by_cases le : s.log ≤ 10
      · exact s.cutoff x wide child h le
      let r := s.log-1
      have hr : s.Big r := ⟨h,by unfold r; omega,by omega⟩
      obtain ⟨a,b⟩ := s.child_valid r hr
      have small : r < k := by unfold r; omega
      exact s.parent r x wide child hr
        (ih _ _ a small) (ih _ _ b small)
    have eq : inner wide child (s.params wide) (s.buffer x wide) =
        some (s.output wide (s.depthRow x)) := done.finish (s.depth_enter x wide child)
    rw [returns,descend]
    exact s.wrap_eq wide true _ _ _ eq

theorem normal (h : s.Valid) :
    descend wide 20 (s.args wide) (s.buffer x wide) =
      some (unit,s.buffer (s.depthRow x) wide) :=
  s.execute x wide 20 h (by have := h.max; omega)

end Node

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

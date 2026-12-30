module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeChildren

@[expose] public section
/-! The right call sees the original right half of the stage
result. Its return preserves the transformed left half, so the two
mutations implement the concatenation in depthFirst. -/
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

def lower := (s.left r).depthRow (s.updated r x)

theorem stage_view (h : s.Big r) :
    window s.base (2*2^r) (s.updated r x) = s.layer r x := by
  rw [← s.half_size r h]
  exact window_patch (NativeGoldNtt.stage_length ..)

theorem lower_view (h : s.Big r) :
    (s.left r).data (s.updated r x) = (s.layer r x).take (2^r) := by
  change window s.base (2^r) _ = _
  rw [window_left,s.stage_view r x h]

theorem upper_view (h : s.Big r) :
    (s.right r).data (s.lower r x) = (s.layer r x).drop (2^r) := by
  unfold lower depthRow write
  change window (s.base+2^r) (2^r) (patch s.base (2^r) _ _) = _
  rw [window_right,s.stage_view r x h]

theorem join (h : s.Big r) :
    (s.right r).depthRow (s.lower r x) = s.depthRow x := by
  let v := depthFirst r (s.depth+1) (s.half*2) s.tw ((s.left r).data (s.updated r x))
  let w := depthFirst r (s.depth+1) (s.half*2+1) s.tw ((s.right r).data (s.lower r x))
  have size : v.length = 2^r :=
    NativeGoldNtt.depthFirst_length _ _ _ _ _ (window_length ..)
  change patch (s.base+2^r) (2^r) (patch s.base (2^r) (s.updated r x) v) w = _
  rw [patch_halves size,← s.half_size r h,updated,write,patch_twice,depthRow,h.log_eq,
    depthFirst,ite_eq_right (show ¬r+1 ≤ 10 by have := h.large; have := h.log_eq; omega)]
  unfold v w
  rw [s.lower_view r x h,s.upper_view r x h,layer,h.log_eq,s.parent_index r h]
  rfl

end Node

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

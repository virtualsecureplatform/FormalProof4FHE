module
public import FormalProof4FHE.HasteBoots.HayateSwitchWidePrefix

@[expose] public section
/-! The four middle pairs of direct and wrapped diagonals.
Each segment includes the next bounds check and the index returned
to the following one. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

namespace MultiplyAccumulate
open Source.Code (Entry Path)

namespace Job
variable (t : Job)

theorem low1 :
    Path vm body (t.frame 54 124 1 1) 6 (t.frame 66 150 2 1) := by
  intro b
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact storeU t.s t.target 1 1

theorem high1 :
    Path vm body (t.frame 66 150 2 1) 8 (t.frame 82 192 2 2) := by
  intro b
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact storeW t.s t.target 2 1

theorem low2 :
    Path vm body (t.frame 82 192 2 2) 7 (t.frame 96 226 3 2) := by
  intro b
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact storeU t.s t.target 2 2

theorem high2 :
    Path vm body (t.frame 96 226 3 2) 7 (t.frame 110 260 3 3) := by
  intro b
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact storeW t.s t.target 3 2

theorem low3 :
    Path vm body (t.frame 110 260 3 3) 8 (t.frame 126 302 4 3) := by
  intro b
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact storeU t.s t.target 3 3

theorem high3 :
    Path vm body (t.frame 126 302 4 3) 6 (t.frame 138 328 4 4) := by
  intro b
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact storeW t.s t.target 4 3

theorem low4 :
    Path vm body (t.frame 138 328 4 4) 9 (t.frame 156 378 5 4) := by
  intro b
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact storeU t.s t.target 4 4

theorem high4 :
    Path vm body (t.frame 156 378 5 4) 5 (t.frame 166 396 5 5) := by
  intro b
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact storeW t.s t.target 5 4

end Job

end MultiplyAccumulate

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

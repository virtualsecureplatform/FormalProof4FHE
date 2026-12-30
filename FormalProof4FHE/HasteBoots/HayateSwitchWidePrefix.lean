module
public import FormalProof4FHE.HasteBoots.HayateSwitchWideStore

@[expose] public section
/-! Load the twelve widened limbs and update the low and wrapped
accumulators in instruction order. At every cut, the live words
are independent of the other locals. -/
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

abbrev body := Code.goldMac
abbrev vm := Code.plain fast

structure Job where
  s : Buffer
  a : Sextic
  b : Sextic

namespace Job
variable (t : Job)

def target := mac t.s t.a t.b

def frame (pc slot u w : ℕ) : Entry Unit Unit :=
  ⟨pc,[(450,pack (part t.s t.target u w)),(1,.ptr 450),(slot,.word w),
    (4,.wide (t.a 0).val),(28,.wide (t.b 0).val),
    (8,.wide (t.a 1).val),(32,.wide (t.b 1).val),
    (12,.wide (t.a 2).val),(36,.wide (t.b 2).val),
    (16,.wide (t.a 3).val),(40,.wide (t.b 3).val),
    (20,.wide (t.a 4).val),(44,.wide (t.b 4).val),
    (24,.wide (t.a 5).val),(48,.wide (t.b 5).val)],()⟩

def args := [Code.borrow body,row t.a,row t.b]

def start := Code.args (Code.external body t.args (pack t.s)) ()

theorem enter :
    (t.frame 26 56 0 0).has (vm.run body (.atBlock 0 t.start) 13) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem low0 :
    Path vm body (t.frame 26 56 0 0) 5 (t.frame 36 74 1 0) := by
  intro b
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact storeU t.s t.target 0 0

theorem high0 :
    Path vm body (t.frame 36 74 1 0) 9 (t.frame 54 124 1 1) := by
  intro b
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact storeW t.s t.target 1 0

end Job

end MultiplyAccumulate

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

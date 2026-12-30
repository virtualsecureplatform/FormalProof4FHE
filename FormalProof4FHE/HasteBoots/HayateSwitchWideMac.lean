module
public import FormalProof4FHE.HasteBoots.HayateSwitchWideDiagonals

@[expose] public section
/-! Run all stores of Ext6Acc160::mac. Observing the mutable caller
slot requires reaching the return. Each of the eleven low and high
limb pairs is checked independently. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

def accumulate (s : Buffer) (a b : Sextic) : Option Buffer :=
  (Code.mutate (Code.plain calls) Code.goldMac 92
    [Code.borrow Code.goldMac,row a,row b] (pack s) ()).map fun t => read t.2.1

namespace MultiplyAccumulate.Job

variable (t : Job)

section
attribute [local irreducible] Machine.run

theorem through :
    Code.Path vm body (t.frame 26 56 0 0) 70 (t.frame 166 396 5 5) := by
  exact (((((((((t.low0.trans t.high0).trans t.low1).trans t.high1).trans t.low2).trans t.high2).trans t.low3).trans t.high3).trans t.low4).trans t.high4)

end

theorem last (b : Bank Unit) :
    (Code.observe vm body (vm.run body ((t.frame 166 396 5 5).start b) 9)).map
      (fun x => read x.2.1) = some t.target := by
  change some (read (put (pack (part t.s t.target 5 5)) 0 5 (t.target.u 5))) = _
  have h : put (pack (part t.s t.target 5 5)) 0 5 (t.target.u 5) =
      pack (part t.s t.target 6 5) := storeU t.s t.target 5 5
  rw [h,done]
  refine congrArg some (read_eq ?_ ?_) <;> intro i <;> fin_cases i <;> rfl

attribute [local irreducible] Machine.run

theorem result :
    (Code.observe vm body (vm.run body (.atBlock 0 t.start) 92)).map
      (fun x => read x.2.1) = some t.target := by
  obtain ⟨b,h⟩ := Code.Entry.restart t.enter
  obtain ⟨c,j⟩ := Code.Entry.restart (t.through b)
  rw [show 92 = 13+(70+9) from rfl,Machine.run_add,h,Machine.run_add,j]
  exact t.last c

end MultiplyAccumulate.Job

theorem accumulate_run (s : Buffer) (a b : Sextic) :
    accumulate s a b = some (mac s a b) := by
  rw [accumulate,calls_eq]
  exact (MultiplyAccumulate.Job.mk s a b).result

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

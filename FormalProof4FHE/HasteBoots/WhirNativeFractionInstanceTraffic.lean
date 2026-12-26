module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceMatrix
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceTraffic
open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirNativeFractionMeter (Log Traffic blocks blockBound)
open WhirHonestLoop (Run)
open WhirForkExecution (scalar)
open WhirSharedSumcheck (etaTag)
noncomputable section

/-- Count the eta draw at the installed transcript offset. The first
input absorbs the two frames and the domain before the receipt is read. -/
theorem charge {pr : Digest} {w : World} {a b : Input} {log : Log} {v : K}
    (start : a.length = 40314) (run : Run w (scalar pr 9 etaTag a) (b,v) log) :
    b.length = 41668 ∧ (∃ t, Traffic log 1 t 41576) ∧ blocks log ≤ 308 := by
  obtain ⟨t,bill⟩ := WhirNativeFractionScalar.requests run
  have len := WhirNativeFractionTraffic.grow run
  rw [start,show etaTag.length = 29 by decide +kernel] at len bill
  have paid := blockBound log
  rw [bill.opened,bill.hashed] at paid
  have hi := bill.high
  exact ⟨len,⟨t,bill⟩,by omega⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceTraffic

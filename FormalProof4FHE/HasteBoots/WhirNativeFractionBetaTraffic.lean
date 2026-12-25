module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionFoldAgree
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionBetaTraffic

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirNativeFractionMeter (Log Traffic)
open WhirNativeFractionScalar (requests)
open WhirHonestLoop (Run)
open WhirForkExecution (scalar)
open WhirAuxBatch (betaTag)
open WhirAuxWire (Pair Cross crossFrame lengths crossSize)

noncomputable section

theorem beta {pr : Digest} {w : World} {a b : Input} {log : Log} {x : Cross} {v : K}
    (pair : Pair) (start : a.length = 37623)
    (run : Run w (scalar pr 9 betaTag (a ++ crossFrame x)) (b,v) log) :
    b.length = 39406 ∧ ∃ t, Traffic log 1 t 39319 := by
  obtain ⟨t,bill⟩ := requests run
  have len := WhirNativeFractionTraffic.grow run
  rw [List.length_append,start,(lengths pair x).2,show crossSize = 439 by decide +kernel,
    show betaTag.length = 24 by decide +kernel] at len bill
  exact ⟨len,t,bill⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionBetaTraffic

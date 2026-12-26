module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveSubmit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveHeader
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

open WhirHonestNativeSeed (Recipe setup ready)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeResult (Roots)
open WhirHonestNativeRecord (issue)
open WhirHonestNativeBoundPlan (recordHeader)
open WhirPbsRows (Ciphertext)

variable (t : Trusted) (x y : Ciphertext 728) (v : Recipe) (roots : Roots) (cursor : Fin 32265)

theorem recorded : Stable (recordHeader t x y v roots cursor) := by
  intro w
  filter_upwards [program (issue (setup t x y v) (ready t x y v)) w] with q eq
  simp only [recordHeader,eq]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveHeader

module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveMain

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObservePack
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroundQueries (answer)
open WhirHonestCompleteTables (src write decoded)
open WhirHonestCompleteMain (Trace edge wire)
open WhirHonestCompleteSupply (Issued covered)
open WhirHonestCompleteSchedule (mine)
open WhirHonestCompleteColumns (desc)
open WhirHonestCompleteHead (key Source)
open WhirStageReader (Spec Message)
open WhirMainInner (Readers)
open WhirLiftCache (Block)
open WhirTableWire (Layout layout Payload)
open WhirTableInput (Side passes parsed payload)
open WhirRootRegistration (root)
open WhirMultiProof (Quartic extValue)
open WhirAuxFork (Parent)
open WhirHonestCompleteSerialized (pack Written)
open WhirHonestCompleteRows (Encoded source)
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

variable {S R : Type} {q g m p r : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (ctx : Digest) (fuel : ℕ)
    (spec : Spec p r) (msg : Message spec)
    (a : Layout m r) (opened : ∀ i, ℕ → Block (a.tables.rows i) 1)
    (mask : ℕ → Block 4 1) (row : ℕ → K) (otp : Quartic) (veil : Fin 228 → Quartic)

open WhirTableSlots (index order)
open WhirHonestCompleteTables (paths)
open WhirHonestCompletePayload (produce)

theorem tablePaths (k : Input) :
    Stable (fun w => paths a opened w k) := by
  apply vector
  intro i
  by_cases h : ∃ j, index a.tables j = i.val
  · simp only [paths,dite_eq_left h]
    exact WhirNativeFractionObserveTree.proof _ _ _ _
  · simp only [paths,dite_eq_right h]
    exact constant _

theorem packed (tr : Trace) :
    Stable (fun w => pack pr grind base ctx spec msg w a opened mask row otp veil tr) := by
  intro w
  filter_upwards [WhirNativeFractionObserveMain.complete pr grind base ctx spec msg
    (layout a) (src a opened mask) row tr otp veil w,
    tablePaths a opened (key tr.x) w] with v data path
  simp only [pack,data,WhirHonestCompleteTables.write,path]

theorem produced :
    Stable (fun w => produce pr grind base ctx fuel spec msg w a opened mask row otp veil) := by
  let seed := mine pr grind base ctx fuel spec msg (layout a) (src a opened mask) row
  have first : Stable (fun w => answer seed w) := program seed
  refine first.bind (g := fun result w => result.map
    (pack pr grind base ctx spec msg w a opened mask row otp veil)) ?_
  rintro (_|tr)
  · exact constant _
  · exact (packed pr grind base ctx spec msg a opened mask row otp veil tr).map some

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObservePack

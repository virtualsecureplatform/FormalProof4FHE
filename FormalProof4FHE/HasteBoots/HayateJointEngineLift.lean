module
public import FormalProof4FHE.HasteBoots.HayateJointEnginePlain

@[expose] public section
/-! Execute the target-slicing closure between computing
the weights and evaluating the lifted sparse terminal. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

namespace Context
variable (c : Context p)

variable (g h : State) (a : Played)

theorem lift_path (mode : p.layout.lift = true) (ok : c.lengths) :
    c.machine.leads (c.atTerminal g h a) (c.compareAt g h a) := by
  let t := c.here a.next
  let z := pointOf a.point
  let sum := elem (c.totalAt g h a)
  let ws := c.boundWeights g a
  let out := elem (c.computed g h a)
  have first := lift_weights c.service c.ready Record.initial t z (c.terms h) sum ws
    (g := fun i => if i = 0 then c.layout.cell else .empty)
    (by change c.layouts = _; rw [layouts,mode]; rfl)
  have slices := (map_targets c.service c.ready Record.initial t z (c.terms h) sum ws).pass
    (c.split_eq ok)
  have call := lift_terminal c.service c.ready Record.initial t z (c.terms h) sum ws r c.split
  have check := c.evaluate g h a ok
  simp only [multi,plain,mode,↓reduceIte] at check
  have read := call.pass (y := (out,Record.initial)) (by exact check)
  exact first.trans (slices.trans (read.trans (lift_end c.service c.ready Record.initial t z sum out)))

theorem terminal_path (ok : c.lengths) :
    c.machine.leads (c.atWeights g h a) (c.compareAt g h a) := by
  apply (c.weight_step g h a).trans
  cases mode : p.layout.lift with
  | false => exact c.plain_path g h a mode ok
  | true => exact c.lift_path g h a mode ok

def seedAt := site 129 (readySeed c.ready (c.here a.next) (pointOf a.point))

def matchesSum := c.computed g h a = c.totalAt g h a

theorem terminal_guard (ok : c.lengths) :
    Deferred.guard c.machine (c.atWeights g h a) (c.matchesSum g h a) (c.seedAt a) := by
  apply c.pre (c.terminal_path g h a ok)
  let t := c.here a.next
  let z := pointOf a.point
  have cmp := (Deferred.compare c.service c.ready Record.initial t z
    (elem (c.totalAt g h a)) (elem (c.computed g h a))).pass
    (y := (Cell.flag (decide (c.computed g h a ≠ c.totalAt g h a)),Record.initial)) rfl
  apply c.pre cmp
  unfold matchesSum
  constructor
  · intro eq
    simp only [ne_eq,eq,not_true_eq_false,decide_false]
    exact equal_sum c.service c.ready Record.initial t z
  intro ne
  rw [decide_eq_true ne]
  exact wrong_sum c.service c.ready Record.initial t z

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

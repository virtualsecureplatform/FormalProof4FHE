module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLayoutGap

@[expose] public section
/-! Read both ordinary histories from the output of the instrumented evaluator. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 32000

namespace Caller.Logged
open HayateRustCalls (Model Call Value)
open HayateRustRun (Effects)
open HayateRustAccepted (Surface)
open HayateRustTokens (Token)
open MachineCode.Erasure (Tape State Base written watch)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open Wire (Bytes)
variable {α T : Type} {m : Model α} {ops : Emission α (Base T)}
    {obj : Setup → Bool → Value α} {a : Setup} {w : World}
    {u y z : State α T} {ts us : List Token} {xs ys : List Bytes} {c : Call α}
    {s : Surface} {e : Trace α (State α T)}

theorem history_written
    (run : History m (effects obj a w ops) (recorded ops w) u z ts xs) :
    written z = (written u).issue ts := by
  induction run with
  | nil => simp [Tape.issue]
  | cons _ _ _ sent _ ih =>
    rw [ih,sent.2.2.2]
    simp only [Tape.issue,List.append_assoc]

theorem port_written (run : (effects obj a w ops).leaf verifyProjected c u y) :
    written y = (written u).enter := by
  simp only [effects,↓reduceIte] at run
  exact run.2.2

theorem return_written (run : (effects obj a w ops).leaf "mir::return" c u y) :
    written y = written u := by
  simp only [effects] at run
  exact (run.2 trivial).2

/-- Operations recorded by the script continuations are precisely
the histories used in the semantic execution. A completed call has
no trailing operations after the second opening. -/
theorem written_pair (run : e.Accepted m (effects obj a w ops) s c u z)
    (initial : written u = Tape.empty)
    (left : History m (effects obj a w ops) (recorded ops w) u e.left.beforePCS ts xs)
    (right : History m (effects obj a w ops) (recorded ops w) e.left.stop e.right.beforePCS us ys) :
    written z = ⟨[ts,us],[]⟩ := by
  rw [return_written run.retired,return_written run.switched,
    port_written (leaf run.switching.verify),history_written right,
    port_written (leaf run.rotation.verify),history_written left,initial]
  rfl

def firstTokens (z : State α T) := (written z).closed[0]?.getD []
def secondTokens (z : State α T) := (written z).closed[1]?.getD []

theorem recovered (run : e.Accepted m (effects obj a w ops) s c u z)
    (initial : written u = Tape.empty) :
    ∃ xs ys,
      History m (effects obj a w ops) (recorded ops w) u e.left.beforePCS (firstTokens z) xs ∧
      History m (effects obj a w ops) (recorded ops w) e.left.stop e.right.beforePCS
        (secondTokens z) ys := by
  obtain ⟨ts,xs,us,ys,left,right⟩ := run.record interprets
  rw [firstTokens,secondTokens,written_pair run initial left right]
  exact ⟨xs,ys,left,right⟩

end Caller.Logged
end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

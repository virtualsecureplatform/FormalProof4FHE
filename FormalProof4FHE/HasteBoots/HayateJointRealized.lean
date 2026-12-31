module
public import FormalProof4FHE.HasteBoots.HayateJointRuntime

@[expose] public section
/-! A successful registered deferred call realizes the
projected byte experiment. Registration of the seed and the final
BatchFold checks are consequences of execution. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open NativeRootMessage (Digest)
open Wire (Bytes)
open Wire.Replay
open PublicCoin (Response)
open InputIndexedOracle (World Byte law shake)
open HayateAverage (mean)
open HayateWave (mass cut)
open MeasureTheory
open Circuit.Replay
open HayateWide.Reversible (run probability)
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

namespace ByteOracle.Xof
variable {L n q k dense : ℕ} {m : Rotation k} {s : Key k}
    {R : Type} [Fintype R] [DecidableEq R]
open Circuit.Replay (PacketAt)
open WhirTableSlots (Tables)
open HayateConsistency (Log agrees)
open HayatePayload (Stream)
variable {a : Setup} {i : Fin 6} {goal : Circuit.Statement k → Prop} {role : Spec i k goal}



namespace Deferred

variable {main : Bool} {task : Spec (Vectors.index main) k goal}

open Submitted (hits)
open NativeBatch.Engine

variable {scanner : task.Scanner a (Outer L)}
    {ns : Output L R → Fin task.schedule.length → Outer L}
    {w : World} {z : Output L R} {names : Names} {keys : List (Hash L)}
    {claim : Circuit.Statement k} {page : Stream} {bs : Bytes}


omit [Fintype R] [DecidableEq R] in
theorem executes (ok : run main scanner ns w z dense names keys claim page bs)
    (safe : ∀ j, ¬ HayateStops.short (response L w (ns z j))) :
    Executed.run main scanner ns w z dense names keys claim page bs := by
  obtain ⟨req,e,parent,child,body,call,names,hits,conditions⟩ := ok
  obtain ⟨pf,read,b,run,_⟩ := (decoded ..).mp call
  let c := load req w a pf
  obtain ⟨mode,small,defaults,bound,pub⟩ := conditions pf ((Vectors.parse_iff ..).mpr read)
  have v := c.validated run.1 bound
  obtain ⟨d,_⟩ := run.1.1.2
  obtain ⟨⟨depth,order⟩,remaining⟩ := pub b
  obtain ⟨dir,trusted,checks,shown⟩ := remaining d v
  have tapes := c.enough b (ns z) depth order safe
  have issued := c.source_issued b run read
  have encoded : Library.Release.encoded a (backend (Single.Xof.hash w)) (Single.Xof.feed w)
      (Parameters.tail a) main req.fit (c.piece b) bs e.state e := by
    rw [mode] at issued
    exact issued
  have h := c.adapt d b.beforeSeed b.supplied
  have align := c.paper_target b v d body
  refine ⟨c.paper b v d body,e,req.plan.count,req.plan.layout.cap,req.fit,req.width,
    c.piece b,pf,encoded,read,c.credentials b v small defaults,h,align,?_⟩
  exact ⟨names,hits,dir,trusted,(c.public_iff b v d body _ _ _ depth run tapes).mpr checks,shown⟩

omit [Fintype R] [DecidableEq R] in
theorem available {rest : SetupTail}
    (safe : ¬(scanner.reader rest ns).stopped (response L w) z) :
    ∀ j, ¬ HayateStops.short (response L w (ns z j)) :=
  fun j bad => safe ⟨j,.inl bad⟩

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

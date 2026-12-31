module
public import FormalProof4FHE.HasteBoots.HayateJointEngineTrace

@[expose] public section
/-! Construct the public target of the opening directly
from the submitted directory and the returned point. The statement
uses the role's row count, even before the width cast. -/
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

variable (b : c.Process)

def arrangement (d : c.Dimensions) : Joint.Layout r :=
  cast (congrArg Joint.Layout c.size.symm) d.layout

def target (i : Fin 6) (d : c.Dimensions) : Circuit.Replay.PacketAt.Output i :=
  ⟨r,c.arrangement d,Rust.elems (stage i).K.log2 b.supplied.val,
    Rust.elems r c.pf.targets.val⟩

theorem target_cast {r n : ℕ} (i : Fin 6) (eq : r = n) (l : Joint.Layout n)
    (x : Joint.Point i) (ys : List Sextic) :
    (⟨n,l,x,Rust.elems n ys⟩ : Circuit.Replay.PacketAt.Output i) =
      ⟨r,cast (congrArg Joint.Layout eq.symm) l,x,Rust.elems r ys⟩ := by
  subst r
  rfl

theorem target_eq (i : Fin 6) (d : c.Dimensions) :
    Vectors.target (c.adapt d b.beforeSeed b.supplied) i = c.target b i d :=
  target_cast i c.size d.layout _ _

theorem source_issued {t : Cursor} (run : c.verifies b t)
    {bs : Bytes} (read : Vectors.codec.read bs = some (c.pf,[])) :
    Release.encoded c.setup c.api c.feed c.rest p.layout.lift c.fit
      (c.piece b) bs t.state t :=
  Release.encoded_done.mpr (Vectors.encoded_iff.mpr ⟨_,read,run.2.2⟩)

theorem sound {t : Cursor} (run : c.verifies b t) (v : Valid c.u c.pf)
    {coins : Fin (dim p+2) → HayateProfiles.Tape} (ok : b.safe coins) :
    ((batch v).trace coins).finalState.check ∧
    ((batch v).trace coins).finalState.xs = List.ofFn (Rust.elems (dim p) b.supplied.val) ∧
    ((batch v).trace coins).opened = Rust.elems r c.pf.targets.val := by
  refine ⟨(c.trace_iff b v ok).mp run.2.1,?_,rfl⟩
  rw [Rust.elems_order (show b.supplied.val.length = dim p from b.size v),b.supplied_eq v ok]
  exact (NativeBatch.point_eq v coins).symm

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

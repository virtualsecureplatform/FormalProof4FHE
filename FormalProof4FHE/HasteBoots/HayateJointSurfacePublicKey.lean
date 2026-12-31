module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePacket

@[expose] public section
/-! A public verifier setup carries the two contexts and both vectors of preprocessed key commitments. Read them back from the same inner setup for the two parent frames. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open HayateRustRun (Run Effects)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface submitted)
open HayateRustRoles (singleGate keySlot mainSlot)
open HayateRustVerifiers (packet setup comparisons gates)
open HayateDesign (Setup)
open HayateLocations (Version)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open Values (item elements)
open Notice.Headers (Session)
open HayateParentBytes (initialCount carryCount)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {α S : Type} {v : Version} {k : ℕ} {i : Entry} {s : Surface} {b : Bool}
    {m : Model α} {fx : Effects α S} {c : Call α} {e : Trace α S} {u z : S}
    {h : Session v k} {a : Setup} {w : World} {pk : HayateStatementWords.Key}

structure Contexts where
  rotation : Digest
  switching : Digest

namespace Contexts

def roots (ctx : Contexts) (a : Setup) (w : World) (pk : HayateStatementWords.Key) :
    ByteOracle.Xof.Deferred.Packed.Adaptive.Roots :=
  ((PublicRows.blindBank ctx.rotation pk).tags a (Wire.Replay.Single.Xof.hash w),
    (PublicRows.switchBank ctx.switching pk).tags a (Wire.Replay.Single.Xof.hash w))

def data (ctx : Contexts) (a : Setup) (w : World) (pk : HayateStatementWords.Key) :
    HayateSetupBytes.Setup :=
  ((ctx.roots a w pk).1,ctx.rotation,ctx.switching,(ctx.roots a w pk).2)

end Contexts

namespace KeyFields
variable {ctx : Contexts} {x y : HayateSetupBytes.Setup} {r t : HayateSetupBytes.Switching}
    {key : Value α}

/-- Read the context and root array from an ExpectedKey. -/
structure Switching (key : Value α) (r : HayateSetupBytes.Switching) : Prop where
  context : key.get 1 = Values.digest r.1
  roots : key.get 2 = Values.roots (List.ofFn r.2)

/-- Read a VerifierSetup under the public API wrapper. -/
structure Inner (key : Value α) (x : HayateSetupBytes.Setup) : Prop where
  main : (key.get 1).get 0 = Values.roots (List.ofFn x.1)
  context : (key.get 1).get 1 = Values.digest x.2.1
  switch : Switching (key.get 2) x.2.2

theorem Switching.unique (one : Switching key r) (other : Switching key t) : r = t :=
  Prod.ext (Values.digest_injective (one.context.symm.trans other.context))
    (List.ofFn_injective (Values.roots_injective (one.roots.symm.trans other.roots)))

theorem Inner.unique (one : Inner key x) (other : Inner key y) : x = y :=
  Prod.ext (List.ofFn_injective (Values.roots_injective (one.main.symm.trans other.main)))
    (Prod.ext (Values.digest_injective (one.context.symm.trans other.context))
      (one.switch.unique other.switch))

abbrev Trusted (key : Value α) (ctx : Contexts) (a : Setup) (w : World)
    (pk : HayateStatementWords.Key) := Inner (key.get 2) (ctx.data a w pk)

structure Headers (h : Session v k) (e : Trace α S) : Prop where
  main : Inner (e.left.call.arg 1) h.x.1
  switch : Switching (e.right.call.arg 2) h.y.1

namespace Headers

theorem root (fields : Headers h e) (run : e.Accepted m fx s c u z) :
    Inner ((c.arg 1).get 2) h.x.1 ∧
    Switching (((c.arg 1).get 2).get 2) h.y.1 := by
  rw [←run.common_setup.2,←run.common_setup.1]
  exact ⟨fields.main,fields.switch⟩

theorem repeated (fields : Headers h e) (run : e.Accepted m fx s c u z) :
    h.y.1 = h.x.1.2.2 :=
  (fields.root run).2.unique (fields.root run).1.switch

theorem prepared (fields : Headers h e) (run : e.Accepted m fx s c u z)
    (pub : Trusted (c.arg 1) ctx a w pk) : h.x.1 = ctx.data a w pk :=
  (fields.root run).1.unique pub

theorem honest (fields : Headers h e) (run : e.Accepted m fx s c u z)
    (pub : Trusted (c.arg 1) ctx a w pk) :
    PublicRows.honest a (Wire.Replay.Single.Xof.hash w) pk h.x := by
  rw [PublicRows.honest,fields.prepared run pub]
  exact ⟨rfl,rfl⟩

end Headers
end KeyFields

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

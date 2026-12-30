module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameSchedules

@[expose] public section
/-! Sound refinement of arbitrary accepted runs of the extracted
projected verifier body, under the stated frame and call semantics.
No well-formedness, acceptance receipt, internal trace or matching
packet is supplied to the theorem. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Model
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
variable {api : Backend} {f : Feed} {rest : SetupTail}
    {arg : Rust.Public} {pf : Rust.Proof} {t : Cursor}

theorem refines (run : runs a api f rest arg pf t) :
    Rust.verify api f rest arg pf a = .done t := by
  unfold runs at run
  obtain ⟨checked,more⟩ := started run (valid_rows _ _ _)
  have pre := (preflight_iff arg pf _ a).mp checked
  unfold preflight at pre
  rw [Rust.verify]
  cases role : arg.role with
  | false =>
    rw [role] at more pre
    exact verifyAt (c := config a api f false) (src := switchSource liveRoots a)
      (switching_track a api f rest arg pf role) rfl rfl pre (valid checked) more
  | true =>
    rw [role] at more pre
    exact verifyAt (c := config a api f true) (src := rotateSource liveRoots a)
      (rotation_track a api f rest arg pf role) rfl rfl pre (valid checked) more

def acceptsRequest (a : Setup) (api : Backend) (f : Feed) (rest : SetupTail)
    (req : Rust.Request) (t : Cursor) :=
  ∃ pf, req.proof.fields = some pf ∧ runs a api f rest req.statement pf t

theorem request {req : Rust.Request} (ok : acceptsRequest a api f rest req t) :
    req.run api f rest a = .done t := by
  obtain ⟨pf,fields,run⟩ := ok
  rw [Rust.Request.run,fields]
  exact refines run

theorem packet {req : Rust.Request} (ok : acceptsRequest a api f rest req t) :
    ∃ out, req.packet a = some out ∧ out.verify api f rest = .done t :=
  (Rust.run_iff api f rest a req t).mp (request ok)

theorem serialized (run : runs a api f rest arg pf t) :
    acceptsRequest a api f rest ⟨arg,.encoded (Rust.codec.encode pf)⟩ t := by
  exact ⟨pf,Rust.roundtrip pf,run⟩

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

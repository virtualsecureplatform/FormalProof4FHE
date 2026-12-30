module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackEntry

@[expose] public section
/-! Acceptance equivalence for the projected verifier at the
extracted-body boundary. It applies to arbitrary caller inputs and
fixes the exact terminal cursor. The two sides need not agree on
the reason for a non-accepting result. -/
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
open Back (Ensures)
variable {api : Backend} {f : Feed} {rest : SetupTail}
    {arg : Rust.Public} {pf : Rust.Proof} {t : Cursor}

theorem realizes (ok : Rust.verify api f rest arg pf a = .done t) :
    runs a api f rest arg pf t := by
  have pre : preflight arg pf a := by
    apply (submit_iff arg pf a).mpr
    rw [Rust.verify_eq] at ok
    cases eq : Rust.submit a arg pf with
    | none => rw [eq] at ok; cases ok
    | some out => exact ⟨out,rfl⟩
  have good := valid ((preflight_iff arg pf (inputs (a := a) api rest arg) a).mpr pre)
  unfold preflight at pre
  rw [Rust.verify] at ok
  unfold runs
  cases role : arg.role with
  | false =>
    rw [role] at ok pre
    exact through_entry (c := config a api f false) (src := switchSource liveRoots a)
      (switching_track a api f rest arg pf role) rfl rfl pre good ok
  | true =>
    rw [role] at ok pre
    exact through_entry (c := config a api f true) (src := rotateSource liveRoots a)
      (rotation_track a api f rest arg pf role) rfl rfl pre good ok

theorem runs_iff : runs a api f rest arg pf t ↔ Rust.verify api f rest arg pf a = .done t :=
  ⟨refines,realizes⟩

theorem request_iff {req : Rust.Request} :
    acceptsRequest a api f rest req t ↔ req.run api f rest a = .done t := by
  constructor
  · exact request
  intro run
  rw [Rust.Request.run] at run
  cases eq : req.proof.fields with
  | none => rw [eq] at run; cases run
  | some pf =>
    rw [eq] at run
    exact ⟨pf,eq,realizes run⟩

theorem bytes_iff {bytes : Bytes} :
    acceptsRequest a api f rest ⟨arg,.encoded bytes⟩ t ↔
      ∃ pf, Rust.codec.read bytes = some (pf,[]) ∧ runs a api f rest arg pf t := by
  rw [request_iff,Rust.encoded_iff]
  simp only [runs_iff]

theorem exact_cursor {s : Cursor} (u : runs a api f rest arg pf s)
    (v : runs a api f rest arg pf t) : s = t :=
  Outcome.done.inj ((refines u).symm.trans (refines v))

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

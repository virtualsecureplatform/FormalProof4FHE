module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderDecode
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedPrepare
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameEquivalence

@[expose] public section
/-! The linked machine has the same accepting traces as the typed
verifier for all inputs. This is an equality of services, so the proof
preserves the exact return cursor and does not assume a successful
execution of a helper in advance. -/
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

namespace Linked
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {api : Backend} {f : Feed} {rest : SetupTail}
    {arg : Rust.Public} {pf : Rust.Proof} {t : Cursor}

def engine (c : Config a) : Engine a where
  global := Code.sexticGlobal
  read := finishRead c.api c.top
  modify := shrinkWrite c

theorem engine_flat (c : Config a) (ok : FlatChannels c) : engine c = Model.engine c := by
  unfold engine
  rw [finishRead_eq,shrinkWrite_eq _ ok]
  rfl

theorem engine_eq (a : Setup) (api : Backend) (f : Feed) (role : Bool) :
    engine (config a api f role) = Model.engine (config a api f role) :=
  engine_flat _ (channels _ _ _ _)

def runs (a : Setup) (api : Backend) (f : Feed) (rest : SetupTail) (arg : Rust.Public)
    (pf : Rust.Proof) (t : Cursor) :=
  match prepareFrame api rest arg pf a with
  | none => False
  | some (frame,s) => accepts (engine (config a api f arg.role)).vm 0 (frame.init s) t

def acceptsRequest (a : Setup) (api : Backend) (f : Feed) (rest : SetupTail)
    (req : Rust.Request) (t : Cursor) :=
  ∃ pf, Reader.submission req.proof = some (some pf) ∧ runs a api f rest req.statement pf t

theorem runs_iff : runs a api f rest arg pf t ↔ Rust.verify api f rest arg pf a = .done t := by
  unfold runs
  rw [prepareFrame_eq,engine_eq]
  exact Model.runs_iff

theorem request_iff {req : Rust.Request} :
    acceptsRequest a api f rest req t ↔ req.run api f rest a = .done t := by
  rw [← Model.request_iff]
  simp only [acceptsRequest,Reader.submission_eq,Option.some.injEq,Model.acceptsRequest,
    runs,Model.runs,prepareFrame_eq,engine_eq]

theorem bytes_iff {bytes : Bytes} :
    acceptsRequest a api f rest ⟨arg,.encoded bytes⟩ t ↔
      ∃ pf, Rust.codec.read bytes = some (pf,[]) ∧ runs a api f rest arg pf t := by
  rw [request_iff,Rust.encoded_iff]
  simp only [runs_iff]

theorem exact_cursor {s : Cursor} (u : runs a api f rest arg pf s)
    (v : runs a api f rest arg pf t) : s = t :=
  Outcome.done.inj ((runs_iff.mp u).symm.trans (runs_iff.mp v))

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

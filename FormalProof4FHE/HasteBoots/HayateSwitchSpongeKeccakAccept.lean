module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakDraw
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightKeccak
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameFile

@[expose] public section
/-! Functional correspondence for projected submissions with one
concrete SHAKE256 stream for digests, field draws and indices. This
uses a fixed function and asserts no distributional property of it. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Source.Code (Entry Path Total)
namespace Sponge
variable {W : Type}

namespace Keccak

open HayateDesign Wire.Replay
open WhirMultiProof (Raw)

def accepts (file : Bytes) (req : Rust.Request) (t : Cursor) :=
  verified file feed req t

attribute [local irreducible] Linked.acceptsFile Rust.execute Rust.Request.run
  api shake256 feed world

theorem returns (file : Bytes) (req : Rust.Request) (t : Cursor) :
    accepts file req t ↔ Rust.Release.returns world file req t := by
  rw [accepts,verified,api_flat,Rust.Release.returns,hash_eq,feed_eq]

theorem execute_iff (file : Bytes) (req : Rust.Request) (t : Cursor) :
    accepts file req t ↔ Rust.execute world file req = .done t :=
  (returns _ _ _).trans Rust.Release.returns_iff

theorem accepts_iff (file : Bytes) (req : Rust.Request) (t : Cursor) :
    accepts file req t ↔ ∃ a, file = Parameters.file a ∧
      ∃ out, req.packet a = some out ∧
        out.verify (Wire.Replay.backend shake256) feed (Parameters.tail a) = .done t := by
  simp only [accepts,verified_iff,Parameters.load_iff,Rust.run_iff]

theorem parsed (file bytes : Bytes) (arg : Rust.Public) (t : Cursor) :
    accepts file ⟨arg,.encoded bytes⟩ t ↔ ∃ a, file = Parameters.file a ∧
      ∃ pf, Rust.codec.read bytes = some (pf,[]) ∧
        Linked.runs a api feed (Parameters.tail a) arg pf t := by
  rw [returns,Rust.Release.parsed,hash_eq,feed_eq,api_flat]

theorem unique {file : Bytes} {req : Rust.Request} {t u : Cursor}
    (ht : accepts file req t) (hu : accepts file req u) : t = u :=
  Outcome.done.inj (((execute_iff _ _ _).mp ht).symm.trans ((execute_iff _ _ _).mp hu))

theorem committed (a : Setup) (req : Rust.Request) (msg : List Raw) (t : Cursor) :
    commitment a (Rust.stageId req.statement) msg = some req.statement.root ∧
      accepts (Parameters.file a) req t ↔
    Rust.rightSize msg req.statement ∧
      Rust.anchored (Wire.Replay.backend shake256) msg req.statement a ∧
      ∃ out, req.packet a = some out ∧
        out.verify (Wire.Replay.backend shake256) feed (Parameters.tail a) = .done t := by
  rw [accepts,committed_iff,Rust.run_iff]

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

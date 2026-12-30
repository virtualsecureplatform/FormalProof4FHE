module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakAdapters
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedFile

@[expose] public section
/-! Functional equivalence on arbitrary files, statements, proof bytes
or raw vectors and original tables. The transcript feed remains a
parameter. This statement is independent of the ideal-oracle bound. -/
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

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire.Replay
open WhirMultiProof (Raw)

def commitment (a : Setup) (i : Fin 6) (msg : List Raw) :=
  Commit.Rows.rootField dispatcher adapter a i msg

theorem commitment_iff (a : Setup) (i : Fin 6) (msg : List Raw) (d : Digest) :
    commitment a i msg = some d ↔
      msg.length = Commit.Rows.width i * (stage i).K ∧
      d = Honest.commit shake256 a i (Rust.source i msg) :=
  Commit.Rows.root_iff dispatcher adapted a i msg d

theorem anchored_iff (a : Setup) (arg : Rust.Public) (msg : List Raw) :
    commitment a (Rust.stageId arg) msg = some arg.root ↔
      Rust.rightSize msg arg ∧ Rust.anchored (Wire.Replay.backend shake256) msg arg a :=
  commitment_iff _ _ _ _

def verified (file : Bytes) (f : Feed) (req : Rust.Request) (t : Cursor) :=
  Linked.acceptsFile api f t file req

attribute [local irreducible] api shake256 Linked.acceptsFile

theorem verified_iff (file : Bytes) (f : Feed) (req : Rust.Request) (t : Cursor) :
    verified file f req t ↔
      ∃ a, Parameters.load file = some a ∧
        req.run (Wire.Replay.backend shake256) f (Parameters.tail a) a = .done t := by
  rw [verified,api_flat,Linked.acceptsFile_iff]
  simp only [Linked.request_iff]

theorem committed_iff (a : Setup) (f : Feed) (req : Rust.Request) (msg : List Raw) (t : Cursor) :
    commitment a (Rust.stageId req.statement) msg = some req.statement.root ∧
      verified (Parameters.file a) f req t ↔
    Rust.rightSize msg req.statement ∧
      Rust.anchored (Wire.Replay.backend shake256) msg req.statement a ∧
      req.run (Wire.Replay.backend shake256) f (Parameters.tail a) a = .done t := by
  rw [anchored_iff,verified_iff,(Parameters.load_iff _ a).mpr rfl]
  simp only [Option.some.injEq,exists_eq_left',and_assoc]

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

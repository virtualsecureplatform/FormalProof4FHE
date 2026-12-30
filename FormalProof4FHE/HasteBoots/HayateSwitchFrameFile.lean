module
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedFile
public import FormalProof4FHE.HasteBoots.HayateSwitchVecReplay

@[expose] public section
/-! Public boundary of the extracted projected verifier.
Run the file-backed loader, decode the submitted bytes or use the
submitted arrays, prepare weights and verify. Acceptance is a normal
frame return with its full oracle log.
Malformed bytes and preflight failures supply no such return. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Rust
open HayateGoldSix (K)
open NativeFields (Goldilocks)
variable {a : Setup} {p q : Plan K}

namespace Release
open HayateSwitch.Source.Linked (runs acceptsFile acceptsFile_iff request_iff)
open InputIndexedOracle (World law)

def returns (w : World) (file : Bytes) (req : Request) (s : Cursor) :=
  acceptsFile (backend (Single.Xof.hash w)) (Single.Xof.feed w) s file req

theorem returns_iff {w : World} {file : Bytes} {req : Request} {s : Cursor} :
    returns w file req s ↔ execute w file req = .done s := by
  simp only [returns,acceptsFile_iff,request_iff,execute]
  cases Parameters.load file <;> simp

theorem submitted {w : World} {req : Request} {s : Cursor} :
    returns w (Parameters.file a) req s ↔ ∃ pf, req.proof.fields = some pf ∧
      runs a (backend (Single.Xof.hash w)) (Single.Xof.feed w) (Parameters.tail a)
        req.statement pf s := by
  rw [returns,acceptsFile_iff,(Parameters.load_iff _ a).mpr rfl]
  simp only [Option.some.injEq,exists_eq_left',HayateSwitch.Source.Linked.acceptsRequest,
    HayateSwitch.Source.Reader.submission_eq]

theorem parsed {w : World} {file bytes : Bytes} {arg : Public} {s : Cursor} :
    returns w file ⟨arg,.encoded bytes⟩ s ↔ ∃ a, file = Parameters.file a ∧
      ∃ pf, codec.read bytes = some (pf,[]) ∧
      runs a (backend (Single.Xof.hash w)) (Single.Xof.feed w) (Parameters.tail a) arg pf s := by
  simp only [returns,acceptsFile_iff,Parameters.load_iff,HayateSwitch.Source.Linked.bytes_iff]

theorem decoded {w : World} {file bytes : Bytes} {arg : Public} {s : Cursor} :
    returns w file ⟨arg,.encoded bytes⟩ s ↔ ∃ a, file = Parameters.file a ∧
      ∃ pf, HayateSwitch.Source.Reader.decode bytes = some (some pf) ∧
      runs a (backend (Single.Xof.hash w)) (Single.Xof.feed w) (Parameters.tail a) arg pf s := by
  rw [parsed]
  simp only [HayateSwitch.Source.Reader.decode_iff]

theorem malformed {w : World} {file bytes : Bytes} {arg : Public}
    (h : parse bytes = none) (s : Cursor) :
    ¬ returns w file ⟨arg,.encoded bytes⟩ s := by
  rw [decoded]
  rintro ⟨_,_,_,read,_⟩
  rw [HayateSwitch.Source.Reader.decode_eq,h] at read
  cases read

theorem decides : ∀ᵐ w ∂law, ∀ file req,
    execute w file req = .reject ∨ ∃! s, returns w file req s := by
  filter_upwards [Rust.decides] with w total
  intro file req
  rcases total file req with reject | ⟨s,ok⟩
  · exact Or.inl reject
  exact Or.inr ⟨s,returns_iff.mpr ok,fun _ h => Outcome.done.inj ((returns_iff.mp h).symm.trans ok)⟩

end Release

end Rust

end Replay

end Wire

end
end FormalProof4FHE.HasteBoots.HayateSwitch

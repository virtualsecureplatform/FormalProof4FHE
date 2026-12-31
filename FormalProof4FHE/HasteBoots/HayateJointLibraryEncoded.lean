module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryEquivalence

@[expose] public section
/-! Interpret arbitrary serialized joint proof fields through the
extracted verify body. Directory validation and the framing of this
nested proof are external to that body. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
open HayateDesign NativeFields
open HayateGoldSix (K)
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Library.JointVM (Inputs Work)
open Model (P Slot Atom stageAt fields digest round elements vector points pair)
set_option maxRecDepth 36000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Library.Release
variable {a : Setup} {j k : Fin 6} {n i d : ℕ} {w : Fin 1024}
    {c : Vectors.Claim w} {u : Vectors.Authentication}
    {h t : Cursor} {api : Backend} {f : Feed} {rest : SetupTail} {role : Bool}

def encoded (a : Setup) (api : Backend) (f : Feed) (rest : SetupTail) (role : Bool)
    {m cap : ℕ} (fit : cap < 2^64) (d : Vectors.Pending m w) (bs : Bytes)
    (value : Digest) (t : Cursor) :=
  ∃ pf, Vectors.codec.read bs = some (pf,[]) ∧
    ∃ h : Vectors.Dimensions d pf cap, Directory.resolve (Vectors.tables d pf) h.valid fit api.hash ∧
      runs a api f rest role h.claim pf.authentication value t

variable {m cap : ℕ} {fit : cap < 2^64} {d : Vectors.Pending m w} {bs : Bytes}

theorem encoded_iff (value : Digest) :
    encoded a api f rest role fit d bs value t ↔
      Vectors.encoded api f rest a role cap fit d bs = .done t ∧ value = t.state := by
  simp only [encoded,runs_iff,Vectors.encoded_iff,Vectors.check_iff]
  constructor
  · rintro ⟨pf,read,h,dir,run,digest⟩
    exact ⟨⟨pf,read,h,dir,run⟩,digest⟩
  rintro ⟨⟨pf,read,h,dir,run⟩,digest⟩
  exact ⟨pf,read,h,dir,run,digest⟩

theorem encoded_done :
    encoded a api f rest role fit d bs t.state t ↔
      Vectors.encoded api f rest a role cap fit d bs = .done t := by
  rw [encoded_iff,and_iff_left rfl]

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

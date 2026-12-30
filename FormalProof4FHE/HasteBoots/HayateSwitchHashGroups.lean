module
public import FormalProof4FHE.HasteBoots.HayateSwitchHashBatch

@[expose] public section
/-! An arbitrary number of messages, including the zero-input case.
The result includes the digest vector and the complete ordered log. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw raw)
open TranscriptFrame (littleEndian)
open Wire

namespace Hashing
variable {n d width : ℕ}


def evalHashes (vm : Machine Data (List Input)) (p : Body) (n : ℕ) (xs : List V) :
    Option Merkle.Hashes := do
  let (.custom (.hashes hs),t) ← Code.eval vm p n xs [] | none
  return (hs,t)

theorem evalHashes_eq {vm : Machine Data (List Input)} {p : Body} {n : ℕ} {xs : List V}
    {e : Frame} {hs : List Digest} {t : List Input}
    (h : Code.Total vm p e n (post hs t)) (ready : e.has (.atBlock 0 (Code.args xs []))) :
    evalHashes vm p n xs = some (hs,t) := by
  obtain ⟨v,s,done,hv,ht⟩ := h.use ready
  unfold evalHashes Code.eval Code.invoke
  rw [done,hv,ht]
  rfl

def groups (api : Backend) (us : List Input) :=
  evalHashes (parentVM api) Code.hashGroups (5+(7*us.length+8)) [.custom (.messages us)]

theorem groups_eq (api : Backend) (us : List Input) :
    groups api us = some (api.groups us,us) := by
  let start : Frame := ⟨0,[(1,.custom (.messages us))],[]⟩
  have path : Path api start 5 (hashing [] [] us) := fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  have result := (full_loop api [] [] us).after path (m := 5+(7*us.length+8)) le_rfl
  rw [Backend.groups_eq]
  exact evalHashes_eq result ⟨rfl,rfl,rfl,trivial⟩

end Hashing

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFeedbackReplies

@[expose] public section
/-! A retry after the first two logged tuple draws would already trigger the exception scan. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open Wire (Bytes)
open InputIndexedOracle (World)
open HayateRustTokens (Token)
open HayateRustPairs (Safe)
open HayateCallList (effective)
open HayateRustAccess (page)
open HayateFlow (Cursor)
open HayateConsistency (Log)
open ByteOracle.Xof.Deferred.Packed.Adaptive.Range (current idBytes)
open HayateDomains (framed)
open HayateQuantumFold (scalar)
open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateLeaves (Sextic decode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

namespace Feedback
variable {w : World} {x y z : Cursor} {ts us vs rest : List Token}
    {xs ys ds ls rs : List Bytes} {a b : Bytes} {n : ℕ} {db : Log Bytes}
open NativeTranscript (utf8 finishField)
open HayateFieldRequest (address)
open HayateTypedInput (prepare query typed marker basis)
open HayateFlow (drawn identity receipt)
open HayateRustChannel (reply)
open HayateRustPrime (gold)
open WhirMultiProof (baseValue)
variable {u v : List ℕ} {tag : Bytes} {f : TranscriptFrame.Frame}
    {i : String}

open HayateRustPairs (first second)
open HayateLookup (Rows rejected)

theorem Read.initial_pair {m d : ℕ} {table : Rows K m d}
    (h : Read w x (coin (utf8 first.label) u ++ coin (utf8 second.label) v ++ rest ++ us) us y ds)
    (cols : d ≤ 2) (small : ∀ i j, HayateStops.small (table i j)) :
    ¬ rejected table (HayateLeaves.decode (reply u)) (HayateLeaves.decode (reply v)) := by
  have all := h.used rfl
  have safe := all.1
  obtain ⟨z,early,late,rfl,left,_⟩ := all.split
  obtain ⟨mid,one,two,rfl,front,back⟩ := left.split
  obtain ⟨r,read,same,rfl,a⟩ := front.coin_data
  obtain ⟨_,_,_,rfl,b⟩ := back.coin_data
  have eq₁ := (List.cons.inj a).1
  have eq₂ := (List.cons.inj b).1
  rw [← eq₁,← eq₂]
  have adj : HayateFramed.adjacent (query x.current first) (query mid.current second) := by
    rw [same]
    exact HayateRustPairs.consecutive front.ready read
  exact fun bad => safe.pair (ls := []) (rs := late) rfl adj (HayateStops.reciprocal cols small bad)

end Feedback

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

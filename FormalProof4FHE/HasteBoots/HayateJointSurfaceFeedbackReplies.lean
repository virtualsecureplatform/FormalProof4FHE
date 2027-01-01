module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFeedbackRead

@[expose] public section
/-! Recover the exact base-field and extension replies from the oracle pages of a recorded call. -/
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

theorem Replay.coin_data (h : Replay w x (coin a u) y ds) :
    ∃ r, HayateStreamField.read w (prepare x.current .extension) a 6 = some r ∧
      y.current = (finishField w r.phase).run.1 ∧
      ds = [address (prepare x.current .extension) a 6] ∧
      scalars w ds = [HayateLeaves.decode (reply u)] := by
  have field := h.post.post.post
  have used : a ≠ identity := by
    obtain ⟨_,run,_⟩ := field.actual
    exact run.scalar.choose_spec.2.2.2.2.2
  obtain ⟨r,read,rfl,rfl,rfl,_,ok⟩ := field.field used
  exact ⟨r,read,rfl,rfl,congrArg (fun z => [z]) (HayateRustChannel.value ok read).symm⟩

theorem Read.coin_value (h : Read w x ts us y ds) (eq : ts = coin a u ++ us) :
    scalars w ds = [HayateLeaves.decode (reply u)] := by
  obtain ⟨_,_,_,_,ans⟩ := (h.used eq).coin_data
  exact ans

theorem Read.prime_value (h : Read w x ts us y ds) (eq : ts = prime a n u ++ us)
    (used : a ≠ identity) :
    ∃ q, ds = [q] ∧ (u.map gold).map baseValue = List.ofFn (HayateCoins.vector n (page w q)) := by
  obtain ⟨_,read,rfl,_,rfl,bound,ok⟩ := (h.used eq).post.post.field used
  exact ⟨_,rfl,HayateRustPrime.answer ok bound read⟩

end Feedback

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

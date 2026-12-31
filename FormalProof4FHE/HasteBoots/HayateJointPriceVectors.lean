module
public import FormalProof4FHE.HasteBoots.HayateJointPricePacket

@[expose] public section
/-! Transfer the receipt bound to arbitrary accepted proof vectors.
An invalid preflight or a failed directory resolution has no normal acceptance. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Verifier (P)
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024
variable {i : Fin 6} {a : Setup} {q : Plan K} {tail : Route q}
    {l : Plan.Layout (P a i) q} {s : Cursor}
    {m n : ℕ} {api : Backend} {f : Feed} {rest : SetupTail}
    {keys : List Bytes}

namespace Vectors
variable {w : Fin 1024} {t cap : ℕ} {role : Bool} {fit : cap < 2^64}
    {u : Claim w} {pf : Proof} {pending : Pending t w}

theorem role_cost (h : verify api f rest a role u pf.authentication = .done s) :
    s.queries.length ≤ (if role then 4522201 else 3012443) ∧
    s.draws.length = (if role then 23 else 9) := by
  obtain ⟨packet,sub,pass⟩ := (accepts ..).mp h
  obtain ⟨low,d0,high,d2⟩ := Verifier.base_cost a
  cases role
  · simp only [submit,Bool.false_eq_true,ite_false] at sub
    split at sub
    · cases Option.some.inj sub
      obtain ⟨size,draws⟩ := Verifier.Packet.packet_cost _ (switchSource liveRoots a)
        (keyFormat liveRoots a) api f (rest := rest) (role := false) pass
      rw [low] at size
      rw [d0] at draws
      exact ⟨size,draws⟩
    contradiction
  simp only [submit,ite_true] at sub
  split at sub
  · cases Option.some.inj sub
    obtain ⟨size,draws⟩ := Verifier.Packet.packet_cost _ (rotateSource liveRoots a)
      (mainFormat liveRoots a) api f (rest := rest) (role := true) pass
    erw [high] at size
    erw [d2] at draws
    exact ⟨size,draws⟩
  contradiction

theorem cost (h : check api f rest a role cap fit pending pf = .done s) :
    s.queries.length ≤ (if role then 4522201 else 3012443) ∧
    s.draws.length = (if role then 23 else 9) := by
  obtain ⟨_,_,done⟩ := check_iff.mp h
  exact role_cost (pf := pf) done

end Vectors

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

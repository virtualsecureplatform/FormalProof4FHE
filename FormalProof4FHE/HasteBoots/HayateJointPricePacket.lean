module
public import FormalProof4FHE.HasteBoots.HayateJointPriceTransition

@[expose] public section
/-! A successful packet has a bounded SHAKE log for every permitted
group partition. Count the shared setup and BatchFold seed explicitly. -/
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

namespace Verifier.Packet
variable (pf : Packet i tail) (src : Source Response (.step l tail))
    (enc : (Route.step l tail).Format Goldilocks) (api : Backend) (f : Feed)
open Usage (sample_step scalar_steps)

def cap (a : Setup) (i : Fin 6) {q : Plan K} (tail : Route q) :=
  6 + (3+(6+1024*treeCost (P a i)+2*q.d+bodyCost tail))

theorem packet_cost {role : Bool}
    (accepted : pf.verify src enc api f rest role = .done s) :
    s.queries.length ≤ cap a i tail ∧ s.draws.length = 2+(3+q.d+tail.cost) := by
  have use := pf.run_cost (s := pf.start api.hash rest role) src enc api f
  obtain ⟨size,draws⟩ := use _ accepted
  have upper : pf.layout.groups ≤ 1024 := pf.layout.count_le.trans pf.width.isLt
  refine ⟨size.trans ?_,draws.trans (Nat.zero_add _)⟩
  rw [start,Cursor.calls]
  change 6+(3+groupedCost a pf) ≤ _
  unfold cap groupedCost
  have := Nat.mul_le_mul_right (treeCost (P a i)) upper
  omega

end Verifier.Packet

namespace Verifier
theorem base_cost (a : Setup) :
    Packet.cap a 0 (.last (P a 1)) = 3012443 ∧ (2+(3+(P a 1).d+(.last (P a 1) : Route _).cost)) = 9 ∧
    Packet.cap a 2 (mainTail a) = 4522201 ∧ (2+(3+(P a 3).d+(mainTail a).cost)) = 23 := by
  simp only [Packet.cap,mainTail,bodyCost,treeCost,Route.cost,P,plan]
  decide +kernel

theorem Opening.cost {pf : Opening a} (accepted : pf.verify api f rest = .done s) :
    s.queries.length ≤ 4522201 ∧ s.draws.length ≤ 23 := by
  obtain ⟨low,d0,high,d2⟩ := base_cost a
  cases pf with
  | inl pf =>
    obtain ⟨size,draws⟩ := pf.packet_cost (switchSource liveRoots a)
      (keyFormat liveRoots a) api f (rest := rest) (role := false) accepted
    rw [low] at size
    rw [d0] at draws
    omega
  | inr pf =>
    obtain ⟨size,draws⟩ := pf.packet_cost (rotateSource liveRoots a)
      (mainFormat liveRoots a) api f (rest := rest) (role := true) accepted
    rw [high] at size
    rw [d2] at draws
    omega

end Verifier

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

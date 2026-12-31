module
public import FormalProof4FHE.HasteBoots.HayateJointQueryPreface

@[expose] public section
/-! An adaptive reader for the entire joint packet. On success, its cost is bounded by the recorded hash and draw count, and no other hash values affect acceptance. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Verifier (P)
open HayateWide (Reads)
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024
variable {i : Fin 6} {a : Setup} {q : Plan K} {tail : Route q}
    {l : Plan.Layout (P a i) q} {s : Cursor}
    {m n : ℕ} {api alt : Backend} {f : Feed} {rest : SetupTail}
    {keys : List Bytes} {A Y : Type} {w : A → Y} {I : Access A Y}

namespace Verifier.Packet
variable (pf : Packet i tail) (src : Source Response (.step l tail))
    (enc : (Route.step l tail).Format Goldilocks)

variable {role : Bool}

def reader (I : Access A Y) (rest : SetupTail) (role : Bool) : Reads A Y Outcome :=
  (pf.preface I rest role).bind fun p =>
    (pf.read_replay (I := I) src enc p.1 p.2).choose

theorem reader_spec (I : Access A Y) (w : A → Y) (rest : SetupTail) (role : Bool) :
    (pf.reader src enc I rest role).result w = pf.verify src enc (I.api w) (I.coins w) rest role ∧
    ∀ t, pf.verify src enc (I.api w) (I.coins w) rest role = .done t →
      (pf.reader src enc I rest role).cost w ≤ t.total := by
  obtain ⟨eq,cost⟩ := pf.preface_ok role I w rest
  have steps := (pf.read_replay (I := I) src enc (I.hash w pf.key)
    (pf.start (I.hash w) rest role)).choose_spec w
  simp only [reader,Reads.result_bind,Reads.cost_bind,eq]
  refine ⟨steps.1,?_⟩
  intro t ok
  rw [Nat.add_comm]
  exact le_trans (Nat.add_le_add_left cost _) (steps.2 t ok)

theorem rerun (ok : pf.verify src enc api f rest role = .done s)
    (same : EqualOn api.hash alt.hash s.queries) :
    pf.verify src enc alt f rest role = .done s := by
  obtain ⟨prior,final⟩ := pf.replay_again src enc (api := api) (alt := alt)
    (f := f) (api.hash pf.key) (pf.start api.hash rest role) s ok same
  obtain ⟨base,seed⟩ := pf.start_again prior
  rw [verify,←replay_eq,base,seed]
  exact final

end Verifier.Packet

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

module
public import FormalProof4FHE.HasteBoots.HayateJointQueryReplay

@[expose] public section
/-! Read the setup and seed before absorbing the header. The resulting cursor accounts for both reads and every frame. -/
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

variable (role : Bool)

def preface (I : Access A Y) (rest : SetupTail) (role : Bool) : Reads A Y (Digest × Cursor) :=
  let k := setupInput role (rest role)
  (I.digest k).bind fun h => (I.digest pf.key).bind fun seed =>
    (I.frames ⟨h,[k,pf.key],[]⟩ (header (i := i) seed pf.point pf.targets)).bind fun t =>
      .done (seed,t)

theorem preface_ok (I : Access A Y) (w : A → Y) (rest : SetupTail) :
    (pf.preface I rest role).result w = (I.hash w pf.key,pf.start (I.hash w) rest role) ∧
    (pf.preface I rest role).cost w ≤ (pf.start (I.hash w) rest role).total := by
  have frames := I.frames_ok w (pf.baseCursor (I.hash w) rest role)
    (header (i := i) (I.hash w pf.key) pf.point pf.targets)
  simp only [preface,Reads.result_bind,Reads.cost_bind,Reads.cost,Reads.result,add_zero]
  refine ⟨Prod.ext rfl frames.1,?_⟩
  refine le_trans ?_ frames.2
  have h := Nat.add_le_add (I.hash_cost w (setupInput role (rest role))) (I.hash_cost w pf.key)
  rw [←Nat.add_assoc,Nat.add_comm]
  exact Nat.add_le_add_left h _

theorem start_again {role : Bool}
    (same : EqualOn api.hash alt.hash (pf.start api.hash rest role).queries) :
    pf.start alt.hash rest role = pf.start api.hash rest role ∧ alt.hash pf.key = api.hash pf.key := by
  obtain ⟨part,last⟩ := same_feed (s := pf.baseCursor api.hash rest role)
    (header (i := i) (api.hash pf.key) pf.point pf.targets) same
  have setup := part _ (by exact List.mem_cons_self)
  have seed := part pf.key (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨?_,seed⟩
  have base : pf.baseCursor alt.hash rest role = pf.baseCursor api.hash rest role := by
    simp only [baseCursor,setup]
  rw [start,base,seed]
  exact last

end Verifier.Packet

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

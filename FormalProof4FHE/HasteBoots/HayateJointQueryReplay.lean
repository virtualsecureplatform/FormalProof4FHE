module
public import FormalProof4FHE.HasteBoots.HayateJointQueryInspect

@[expose] public section
/-! Freeze the authenticated BatchFold seed once, before the first sumcheck. Both the decision tree and the oracle substitution proof use the same seed. -/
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

def advance (api : Backend) (f : Feed) (seed : Digest) (z : Samples i Ext) (mix : Scales (pf.width.val+1) Ext) (s : Cursor) : Outcome :=
  let style := pf.style (fun _ => seed)
  let v := firstView a i pf.point pf.targets z pf.answers mix
  let t := Cursor.feed api.hash s [⟨8,List.ofFn (style.roots 1)⟩]
  sample api.hash f t [request 3 (q.m*q.t)] (first (s := tail) src.steps.2).points.read fun u t' =>
    let a' := Cursor.feed api.hash t' [fieldFrame 6 (flatten pf.replies)]
    sample api.hash f a' [request 4 (P a i).count] src.steps.1.ids.read fun ids t'' =>
      pf.inspect api mix ids t'' fun y w =>
        sample api.hash f w (batchFrames (v.sparse y) ids) (src.steps.1.coeff ids).read fun β w' =>
          scalars api.hash f src.coin q.d w' (v.batch y ids β) pf.polys fun γ value =>
            verifyBody api f style src.coin tail enc.2 src.steps.2 pf.suffix (sexticFmt q) 1
              (v.advanceView enc.1.val enc.1.property y ids β u pf.replies γ value)

def replay (api : Backend) (f : Feed) (seed : Digest) (s : Cursor) : Outcome :=
  sample api.hash f s [request 3 ((P a i).m*(P a i).t)] src.steps.1.points.read fun z t =>
    let u := Cursor.feed api.hash t [fieldFrame 6 (flat pf.answers)]
    sample api.hash f u [request 7 (pf.width.val+1)] ((standard a).draw pf.width).read
      (pf.advance src enc api f seed z)


theorem replay_eq (s : Cursor) :
    pf.replay src enc api f (api.hash pf.key) s = pf.run src enc api f s := rfl

theorem read_replay (seed : Digest) :
    Access.Runnable (fun w => pf.replay src enc (I.api w) (I.coins w) seed) := by
  unfold replay advance
  exact Access.draw fun _ => Access.bind_draw fun _ => Access.bind_draw fun _ =>
    Access.bind_draw fun _ => pf.read_inspect fun _ => Access.draw fun _ =>
      Access.scalar_steps _ _ _ fun _ _ => Access.body _ _ _ _ _ _ _

theorem replay_again (seed : Digest) :
    Stable api.hash alt.hash (pf.replay src enc api f seed) (pf.replay src enc alt f seed) := by
  unfold replay advance
  exact Stable.draw fun _ => Stable.bind_draw fun _ => Stable.bind_draw fun _ =>
    Stable.bind_draw fun _ => pf.inspect_again fun _ => Stable.draw fun _ =>
      Stable.scalar_steps _ _ _ fun _ _ => Stable.body _ _ _ _ _ _ _

end Verifier.Packet

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

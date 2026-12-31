module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryBatch

@[expose] public section
/-! The nonterminal tail of a joint round calls the next
iteration on the updated view. This covers both base and extension claims. -/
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

open Model (Config)
variable {cfg : Config a} {b : Inputs (Atom a)} {v : View (P a j)}
    {x : Rust.Round} {layer : ℕ} {y : (P a j).Col → K} {ids : (P a j).Draws}
    {o : Outcome} {s r : Site (Atom a) Cursor}


def advance (cfg : Config a) (v : View (P a j)) (y : (P a j).Col → K)
    (ids : (P a j).Draws) (h : Cursor) (x : Rust.Round) (z : (P a k).Points)
    (size : (P a j).k = 2^(P a k).d * (P a k).k)
    (len : (P a j).m = (P a k).m + (P a k).d)
    (cont : View (P a k) → Cursor → Outcome) :=
  sample cfg.api.hash cfg.feed h (batchFrames (v.sparse y) ids)
    ((channel liveRoots a j).coeff ids).read fun β t =>
      Rust.steps cfg.api cfg.feed cfg.coin (P a k).d x.polys.val t (v.batch y ids β) fun γ e =>
        cont (Model.childView x z γ e ((Model.updated v y ids β).shrink size len γ))

theorem proceed {z : (P a k).Points} {cont : View (P a k) → Cursor → Outcome}
    (step : i < b.size) (stage : b.stage i = stageAt a j)
    (layer : b.stage (i+1) = stageAt a k) (child : Model.nextStage j = k)
    (size : (P a j).k = 2^(P a k).d * (P a k).k)
    (len : (P a j).m = (P a k).m + (P a k).d)
    (here : b.round i = Model.round x) (count : x.polys.val.length = (P a k).d)
    (more : ∀ (v : View (P a k)) t, v.answers = x.response (P a k) →
      realizes cfg (phase b (i+1) v t) (cont v t)) :
    realizes cfg (assembled b i v y ids h (Model.points z).cell (.present (b.stage (i+1)).cell))
      (advance cfg v y ids h x z size len cont) := by
  refine reduce_claims stage ?_
  intro β t
  refine run_polys step here count ?_
  intro γ e s
  exact leads (shrink layer child size len x z γ) (more _ _ rfl)

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

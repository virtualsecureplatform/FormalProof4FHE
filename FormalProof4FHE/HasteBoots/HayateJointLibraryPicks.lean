module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryBase

@[expose] public section
/-! The same challenge dispatcher handles points for
the child and indices for the current stage, with distinct frames. -/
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

variable {mix : Atom a} {z child : Slot a} {last : List Sextic} {root : Digest}

theorem point_offer {arg : Slot a} (eq : arg = (stageAt a j).cell) :
    let frame := request 3 ((P a j).m * (P a j).t)
    let s := h.feed cfg.api.hash [frame]
    (service cfg).modify 168 (tape h) [arg] h =
      (cfg.feed.get (channel liveRoots a j).points.read s.state).map
        (fun y => written (Model.points y).cell s.ask) := by
  subst arg
  exact wrap_offer (cfg := cfg) (h := h) _ (channel liveRoots a j).points.read
    (fun y => (Model.points (j := j) y).cell)

theorem index_offer (stage : b.stage i = stageAt a j) :
    let s := h.feed cfg.api.hash [request 4 (P a j).count]
    (service cfg).modify 182 (tape h) [(b.stage i).cell] h =
      (cfg.feed.get (channel liveRoots a j).ids.read s.state).map
        (fun ids => written (.custom (.index j ids)) s.ask) := by
  rw [stage]
  exact wrap_offer (cfg := cfg) (h := h) _ (channel liveRoots a j).ids.read
    (fun ids => .custom (.index j ids))

theorem pick {cont : (P a j).Draws → Cursor → Outcome}
    (stage : b.stage i = stageAt a j)
    (more : ∀ ids t, realizes cfg (columns b i v mix t z child ids) (cont ids t)) :
    realizes cfg ⟨127,(state v mix h).ready b i z child,h⟩
      (sample cfg.api.hash cfg.feed h [request 4 (P a j).count]
        (channel liveRoots a j).ids.read cont) := by
  refine sampled (pack := fun ids t => written (.custom (.index j ids)) t)
    (JointVM.pick (service cfg) b h (state v mix h) i z child)
    (index_offer (cfg := cfg) (h := h) stage) ?_
  exact more

theorem last_table {cont : (P a j).Draws → Cursor → Outcome}
    (ok : Valid b) (endAt : i = b.links) (stage : b.stage i = stageAt a j)
    (table : b.last = Model.fields last)
    (more : ∀ ids t, realizes cfg (columns b i v mix t JointVM.vacant .absent ids) (cont ids t)) :
    realizes cfg ((state v mix h).loop b i h)
      (sample cfg.api.hash cfg.feed (h.feed cfg.api.hash [fieldFrame 12 (last.map value)])
        [request 4 (P a j).count] (channel liveRoots a j).ids.read cont) := by
  subst i
  let m := service cfg
  let w := state v mix
  let u := h.feed cfg.api.hash [fieldFrame 12 (last.map value)]
  refine leads (JointVM.no_child m b h (w h) ok.fit) ?_
  have op : m.modify 169 (tape h) [.word 12,b.last.cell] h = some (written .empty u) := by
    rw [field,table,Model.elements_fields]
    rfl
  refine leads ((JointVM.final_table m b h (w h) b.links).pass op) ?_
  refine leads (JointVM.enter_last m b u (w u) b.links) ?_
  exact pick (h := u) (mix := mix) stage more

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

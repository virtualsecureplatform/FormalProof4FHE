module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryPicks

@[expose] public section
/-! Read, bind and sample the child before inspecting the
parent opening, respecting the actual call and transcript order. -/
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

def between (cfg : Config a) (j k : Fin 6) (root : Digest) (x : Rust.Round)
    (h : Cursor) (cont : (P a k).Points → (P a j).Draws → Cursor → Outcome) :=
  let u := h.feed cfg.api.hash [⟨8,List.ofFn root⟩]
  sample cfg.api.hash cfg.feed u [request 3 ((P a k).m * (P a k).t)]
    (channel liveRoots a k).points.read fun z s =>
      sample cfg.api.hash cfg.feed (s.feed cfg.api.hash [fieldFrame 6 (x.answers.val.map value)])
        [request 4 (P a j).count] (channel liveRoots a j).ids.read (cont z)

theorem borrow (r : Digest) :
    (service cfg).read 178 [Model.digest r] h = some (Model.digest r,h) := by
  change (Shake.borrow r).map (fun d => (Model.digest d,h)) = _
  rw [Shake.borrow_eq]
  rfl

theorem child_entry {cont : (P a k).Points → (P a j).Draws → Cursor → Outcome}
    (ok : Valid b) (step : i < b.links) (stage : b.stage i = stageAt a j)
    (layer : b.stage (i+1) = stageAt a k)
    (here : b.round i = Model.round x) (key : b.roots.get i = Model.digest root)
    (more : ∀ z ids t, realizes cfg (columns b i v mix t (Model.points z).cell
      (.present (b.stage (i+1)).cell) ids) (cont z ids t)) :
    realizes cfg ((state v mix h).loop b i h) (between cfg j k root x h cont) := by
  let m := service cfg
  let w := state v mix
  let u := h.feed cfg.api.hash [⟨8,List.ofFn root⟩]
  have limit := ok.fit
  refine leads (JointVM.have_child m b h (w h) i step (by omega)) ?_
  refine leads (JointVM.root_load m b h (w h) i (.digest root) (by rw [ok.length.2]; exact step) key) ?_
  refine leads ((JointVM.borrow_root m b h (w h) i (.digest root)).pass (borrow root)) ?_
  refine leads ((JointVM.bind_root m b h (w h) i (.digest root)).pass (bind root h)) ?_
  unfold between
  refine sampled (pack := fun z t => written (Model.points (a := a) (j := k) z).cell t)
    (JointVM.next_points m b u (w u) i)
    (point_offer (cfg := cfg) (h := u) (congrArg Layer.cell layer)) ?_
  intro z s
  let p := (Model.points (a := a) (j := k) z).cell
  let t := s.feed cfg.api.hash [fieldFrame 6 (x.answers.val.map value)]
  refine leads (JointVM.extension_load m b s (w s) i p (by rw [ok.length.1]; exact step)) ?_
  have op : m.modify 169 (tape s) [.word 6,(b.round i).answers.cell] s = some (written .empty t) := by
    rw [field,here,Model.round]
    simp only [Model.elements_fields]
    rfl
  refine leads ((JointVM.child_answers m b s (w s) i p).pass op) ?_
  refine leads (JointVM.enter_child m b t (w t) i p) ?_
  exact pick (h := t) (mix := mix) stage (more z)

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

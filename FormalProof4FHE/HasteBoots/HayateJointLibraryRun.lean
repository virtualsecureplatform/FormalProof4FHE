module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryLaunch

@[expose] public section
/-! Start the transcript from the public inputs and follow
both possibilities of the input-shape guard, with no preflight hypothesis. -/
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

variable {tail : Route (P a k)} {tailEnc : tail.Format Goldilocks}
    {cs : Channels Response tail} {l : Plan.Layout (P a j) (P a k)}
variable {src : PublicCoin.Source Response (.step l tail)}
    {fmt : (Route.step l tail).Format Goldilocks}

theorem run (ok : Valid (load a role rest cfg.api c u))
    (route : Starts cfg (load a role rest cfg.api c u) src fmt)
    (pre : Vectors.preflight j tail c u) :
    let b := load a role rest cfg.api c u
    let s := Vectors.start c cfg.api.hash rest role
    realizes cfg (b.before 73 (initial role rest cfg.api c))
      (Vectors.run src fmt cfg.api cfg.feed c u s) := by
  intro b s
  let m := service cfg
  let init := initial role rest cfg.api c
  have op : m.read 167 [b.params,b.claim] init = some (tape s,s) :=
    start_eq (a := a) (u := u)
  refine leads ((JointVM.transcript m b init).pass op) ?_
  unfold Vectors.run
  rw [route.first]
  refine sampled (pack := fun z t => written (Model.points (j := j) z).cell t)
    (JointVM.points m b s (tape s)) (point_offer (cfg := cfg) (h := s)
      (congrArg Layer.cell route.stage)) ?_
  intro z t
  let p := (Model.points (a := a) (j := j) z).cell
  let y := t.feed cfg.api.hash [fieldFrame 6 (u.answers.val.map value)]
  have vals : m.modify 169 (tape t) [.word 6,b.answers.cell] t = some (written .empty y) := by
    rw [field]
    change some (written (a := a) .empty (t.feed cfg.api.hash
      [fieldFrame 6 (elements (Model.fields (a := a) u.answers.val).cell)])) = _
    rw [Model.elements_fields]
  refine leads ((JointVM.answers m b t (tape t) p).pass vals) ?_
  refine sampled (pack := fun x t => written (.custom (.weights (w.val+1) x)) t)
    (JointVM.draw m b y (tape y) p) (draw_head (cfg := cfg) (h := y) c) ?_
  intro mix cursor
  exact leads (launch (h := cursor) (role := role) (rest := rest) (c := c) (u := u) route.top z mix)
    (transition ok route pre z mix)

theorem verifyAt
    (route : Starts cfg (load a role rest cfg.api c u) src fmt)
    (matchesShape : shape a role c u ↔ Vectors.preflight j tail c u) :
    let b := load a role rest cfg.api c u
    realizes cfg (b.entry (initial role rest cfg.api c))
      (Vectors.verifyAt src fmt cfg.api cfg.feed rest role c u) := by
  have test := entry (a := a) (role := role) (rest := rest) (api := cfg.api)
    (c := c) (u := u) (h := initial role rest cfg.api c) (service cfg)
  unfold Vectors.verifyAt
  split
  · rename_i pre
    have good := matchesShape.mpr pre
    exact leads (test.1 good) (run (valid good) route pre)
  rename_i no
  exact denied (test.2 (mt matchesShape.mp no))

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

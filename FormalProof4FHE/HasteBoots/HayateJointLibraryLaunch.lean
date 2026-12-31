module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryTransition

@[expose] public section
/-! Run the width-dependent draw, including the nonzero
and upper bounds, and the initial dot product and point residual. -/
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

theorem draw_head (c : Vectors.Claim w) :
    let s := h.feed cfg.api.hash [request 7 c.targets.length]
    (service cfg).modify 170 (tape h) [.word 7,.word c.targets.length] h =
      (cfg.feed.get ((standard a).draw w).read s.state).map
        (fun x => written (.custom (.weights (w.val+1) x)) s.ask) := by
  rw [c.size]
  change wrap (tape h) h (draw cfg h (w.val+1)) = _
  rw [draw,dite_eq_left w.isLt]
  exact wrap_offer (cfg := cfg) (h := h) _ ((standard a).draw w).read
    (fun x => .custom (.weights (w.val+1) x))

theorem initial_value (c : Vectors.Claim w) (mix : Scales (w.val+1) K) :
    (service cfg).read 171 [.custom (.weights _ mix),(Model.fields c.targets).cell] h =
      some (Model.scalar (dot mix (Rust.elems _ c.targets)),h) := by
  change (Model.dotExt (.custom (.weights _ mix)) (Model.fields (a := a) c.targets).cell).map
    (·,h) = _
  have bound : w.val+1 ≤ 2^63 := by omega
  rw [Model.dotWeights_run mix _ (by rw [Model.elements_fields,List.length_map,c.size]) bound,
    Model.elements_fields]
  rfl

theorem launch (top : cfg.top = j) (pts : (P a j).Points) (mix : Scales (w.val+1) K) :
    let b := load a role rest cfg.api c u
    (machine cfg).leads ⟨94,b.mix (tape h) (Model.points pts).cell (.custom (.weights _ mix)),h⟩
      ((state (head a j c u pts mix) (.weights _ mix) h).loop b 0 h) := by
  intro b
  let m := service cfg
  let z := (Model.points pts).cell
  let x := Atom.weights (a := a) _ mix
  let v := Model.scalar (a := a) (dot mix (Rust.elems _ c.targets))
  let r := Cell.custom (Atom.residual j (Verifier.atPoint a j (Rust.elems _ c.point)))
  have op : m.read 172 [b.point.cell] h = some (r,h) := by
    change some (startPoint cfg.top (Model.fields c.point).cell,h) = _
    rw [top,startPoint,Model.elements_fields]
    rfl
  exact ((JointVM.value m b h (tape h) z x).pass (initial_value c mix)).trans
    (((JointVM.residual m b h (tape h) z v x).pass op).trans
      (JointVM.launch m b h (tape h) z v r x))

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

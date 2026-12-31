module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryLoop

@[expose] public section
/-! Join the grouped base branch to the complete extension
loop. The stage and channel obligations depend only on the schedule. -/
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

structure Starts (cfg : Config a) (b : Inputs (Atom a)) (src : PublicCoin.Source Response (.step l tail))
    (fmt : (Route.step l tail).Format Goldilocks) : Prop where
  top : cfg.top = j
  stage : b.stage 0 = stageAt a j
  lt : 0 < b.links
  succ : Model.nextStage j = k
  coin : src.coin = cfg.coin
  first : src.steps.1 = channel liveRoots a j
  enc : fmt.1.val = encoding liveRoots a j
  track : Follows b 0 k tail fmt.2 src.steps.2

theorem transition
    (ok : Valid (load a role rest cfg.api c u))
    (route : Starts cfg (load a role rest cfg.api c u) src fmt)
    (pre : Vectors.preflight j tail c u)
    (pts : (P a j).Points) (mix : Scales (w.val+1) K) :
    realizes cfg ((state (head a j c u pts mix) (.weights _ mix) h).loop
      (load a role rest cfg.api c u) 0 h)
      (Vectors.transition src fmt cfg.api cfg.feed c u pts mix h) := by
  have data := whole a role rest cfg.api c u
  obtain ⟨root,rs,x,xs,r,e⟩ := data.split ok route.lt
  rw [r,e] at data
  let v := head a j c u pts mix
  let proceedWith := Rust.loop cfg.api cfg.feed cfg.coin u.finalTable.val tail fmt.2 src.steps.2
    (sexticFmt (P a k)) root rs x xs
  let cont := fun z (ids : (P a j).Draws) t => Vectors.inspect (i := j) c u cfg.api mix ids t
    (fun y s => advance cfg v y ids s x z fmt.1.property.size fmt.1.property.len proceedWith)
  have dims := (Vectors.preflight_iff _ _ _ _).mp pre
  simp only [Vectors.transition,r,e,route.first,route.track.channel_eq,route.coin,route.enc]
  refine child_entry (h := h) (cont := cont) (v := v) (mix := .weights _ mix)
    ok route.lt route.stage route.track.here data.here data.key ?_
  intro z ids t
  refine inspect_head (j := j) (mix := mix) (startPts := pts) dims.2.1 dims.2.2.1 route.stage ?_
  intro y s
  exact proceed (cont := proceedWith) (by rw [ok.length.1]; exact route.lt) route.stage
    route.track.here route.succ fmt.1.property.size fmt.1.property.len data.here
    (ok.counts route.lt route.track.here data.here).2
    (fun _ _ ans => loop ok route.track data ans)

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

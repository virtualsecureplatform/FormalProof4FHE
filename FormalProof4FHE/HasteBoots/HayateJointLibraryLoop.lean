module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryRoute

@[expose] public section
/-! The main extension loop agrees on all outcomes,
including missing coins and every rejected authentication. -/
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

variable {rs : List Digest} {root next : Digest} {xx : Rust.Round}
    {xs : List Rust.Round} {last : List Sextic}
variable {rte : Route (P a j)} {enc : rte.Format Goldilocks} {ch : Channels Response rte}
variable {tail : Route (P a k)} {tailEnc : tail.Format Goldilocks}
    {cs : Channels Response tail} {l : Plan.Layout (P a j) (P a k)}

theorem step_route (ok : Valid b) (stage : b.stage (i+1) = stageAt a j)
    (lt : i+1 < b.links) (succ : Model.nextStage j = k) (link : Route.Link l)
    (track : Follows b (i+1) k tail tailEnc cs)
    (ih : entered cfg b (i+1) tail tailEnc cs) :
    entered cfg b i (.step l tail) (⟨encoding liveRoots a j,link⟩,tailEnc)
      (channel liveRoots a j,cs) := by
  intro root rs x xs last v h pending eq
  obtain ⟨next,rs',xx,xs',rfl,rfl⟩ := pending.more.split ok lt
  have rest := pending.more
  let proceedWith := Rust.loop cfg.api cfg.feed cfg.coin last tail tailEnc cs
    (sexticFmt (P a k)) next rs' xx xs'
  let cont := fun z ids t => Rust.inspect cfg.api (sexticFmt (P a j)) root x v.rows ids t
    (fun y u => advance cfg v y ids u xx z link.size link.len proceedWith)
  erw [Rust.loop,track.channel_eq]
  refine child_entry (h := h) (cont := cont) (v := v) (mix := .rows _ v.rows)
    ok lt stage track.here rest.here rest.key ?_
  intro z ids t
  have old : i < b.links := by omega
  refine inspect ok old stage pending.here pending.key (ok.counts old stage pending.here).1 eq ?_
  intro y s
  exact proceed (cont := proceedWith) (by rw [ok.length.1]; exact lt) stage track.here
    succ link.size link.len rest.here (ok.counts lt track.here rest.here).2 (fun _ _ ans => ih rest ans)

theorem loop (ok : Valid b) (track : Follows b i j rte enc ch) :
    entered cfg b i rte enc ch := by
  induction track with
  | last stage endAt => exact end_route ok stage endAt
  | step stage lt succ link more ih => exact step_route ok stage lt succ link more ih

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

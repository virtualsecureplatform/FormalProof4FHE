module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryObserved

@[expose] public section
/-! Fetch the extension indexed one behind the current
stage and authenticate it under the matching root. -/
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

variable {root : Digest} {z child : Slot a} {cont : ((P a j).Col → K) → Cursor → Outcome}

theorem inspect (ok : Valid b) (step : i < b.links)
    (layer : b.stage (i+1) = stageAt a j)
    (here : b.round i = Model.round x) (key : b.roots.get i = Model.digest root)
    (len : x.answers.val.length = 2^(P a j).d * (P a j).t)
    (eq : v.answers = x.response (P a j))
    (more : ∀ y t, realizes cfg (assembled b (i+1) v y ids t z child) (cont y t)) :
    realizes cfg (columns b (i+1) v (.rows _ v.rows) h z child ids)
      (Rust.inspect cfg.api (sexticFmt (P a j)) root x v.rows ids h cont) := by
  let m := service cfg
  let w := state v (.rows _ v.rows) h
  let t := Atom.index j ids
  have limit := ok.fit
  have small : i < 2^64 := by omega
  refine leads (JointVM.later_round m b h w i z child t small (by rw [ok.length.1]; exact step)) ?_
  refine leads (JointVM.later_root m b h w i z child t (.digest root) small
    (by rw [ok.length.2]; exact step) key) ?_
  have op : m.read 186 [(b.round i).opening,(b.stage (i+1)).cell,.custom (.digest root),
      .custom t,.flag false] h = some (Model.auth cfg.api a j (Serialize.opening x) root ids false h) := by
    rw [here,layer]
    change (if Model.stageKey (stageAt a j).cell = some j then some _ else none) = _
    rw [Model.key,ite_eq_left rfl]
  rw [Model.auth,Serialize.opening_eq,show Model.format a j false = sexticFmt (P a j) from rfl] at op
  refine leads ((JointVM.authenticate m b h w i z child t (.digest root)).pass op) ?_
  unfold Rust.inspect
  cases (sexticFmt (P a j)).authenticate cfg.api x.opening root ids with
  | none => exact denied (JointVM.wrong_root m b h w i z child t)
  | some ks =>
    exact observations (cfg := cfg) (h := h.record ks) (z := z) (child := child)
      (ids := ids) here len eq more

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

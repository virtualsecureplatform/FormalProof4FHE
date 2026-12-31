module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryHead

@[expose] public section
/-! The paired base openings are checked before any
coefficient is read. Success gives the exact log used by the verifier. -/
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

variable {startPts : (P a j).Points} {mix : Scales (w.val+1) K}
    {z child : Slot a} {cont : ((P a j).Col → K) → Cursor → Outcome}

theorem inspect_head (len : u.answers.val.length = (P a j).t * (w.val+1))
    (count : u.base.val.length = c.layout.groups)
    (stage : (load a role rest cfg.api c u).stage 0 = stageAt a j)
    (more : ∀ y t, realizes cfg (assembled (load a role rest cfg.api c u) 0
      (head a j c u startPts mix) y ids t z child) (cont y t)) :
    realizes cfg (columns (load a role rest cfg.api c u) 0
      (head a j c u startPts mix) (.weights _ mix) h z child ids)
      (Vectors.inspect (i := j) c u cfg.api mix ids h cont) := by
  let b := load a role rest cfg.api c u
  let v := head a j c u startPts mix
  let r := state v (.weights _ mix) h
  let m := service cfg
  let t := Atom.index j ids
  refine leads (JointVM.first m b h r z child t) ?_
  have auth : m.read 185 [b.pairs,(b.stage 0).cell,.custom t] h =
      record h (c.layout.authenticate (i := j) cfg.api (Vectors.base c u) ids) := by
    rw [stage]
    exact congrArg (record h) (parallel_eq (role := role) (rest := rest) (api := cfg.api) ids count)
  have call := JointVM.groups m b h r z child t
  unfold Vectors.inspect
  cases get : c.layout.authenticate (i := j) cfg.api (Vectors.base c u) ids with
  | none =>
    rw [get,record] at auth
    exact leads (call.pass auth) (denied (JointVM.denied m b h r z child t))
  | some ks =>
    rw [get,record_eq] at auth
    simp only [ite_eq_left (Vectors.sized get)]
    exact leads (call.pass auth) (leads (combined (cfg := cfg) (h := h.record ks)
      (role := role) (rest := rest) (z := z) (child := child) len count get startPts mix)
        (more _ _))

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

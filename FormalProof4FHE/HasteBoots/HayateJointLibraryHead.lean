module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryInspect

@[expose] public section
/-! In the base layer the answer matrix is row-major.
The mixed scalar replicated over a table collapses to itself. -/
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

def head (a : Setup) (j : Fin 6) (c : Vectors.Claim w) (u : Vectors.Authentication)
    (pts : (P a j).Points) (mix : Scales (w.val+1) K) : View (P a j) :=
  Verifier.firstView a j (Rust.elems _ c.point) (Rust.elems _ c.targets) pts
    (Vectors.replies _ _ u.answers.val) mix

theorem assemble_head (len : u.answers.val.length = (P a j).t * (w.val+1))
    (ids : (P a j).Draws) (y : (P a j).Col → K) (pts : (P a j).Points)
    (mix : Scales (w.val+1) K) :
    let v := head a j c u pts mix
    claimHead a j (Model.scalar v.value) (Model.points pts).cell
      (Model.fields u.answers.val).cell mix ids
      (Model.vector (Model.requested (p := P a j) ids y)).cell = (Model.bundle v y ids).cell := by
  intro v
  simp only [claimHead,Model.elements_fields,Model.elements_vector,List.length_map,len,
    Nat.mul_div_cancel _ (Nat.succ_pos _),Model.bundle,claimValues,View.sparse,v,head,Verifier.firstView]
  erw [Verifier.collapse_scalar]
  rfl

theorem combined (len : u.answers.val.length = (P a j).t * (w.val+1))
    (count : u.base.val.length = c.layout.groups) {ks : List Bytes}
    (auth : c.layout.authenticate (i := j) cfg.api (Vectors.base c u) ids = some ks)
    (pts : (P a j).Points) (mix : Scales (w.val+1) K) :
    let b := load a role rest cfg.api c u
    let v := head a j c u pts mix
    let y := Vectors.combined (i := j) c u ids mix
    (machine cfg).leads ⟨146,(state v (.weights _ mix) h).decision b z child (.index j ids) (.flag true),h⟩
      (assembled b 0 v y ids h z child) := by
  intro b v y
  let m := service cfg
  let t := Atom.index j ids
  let r := state v (.weights _ mix) h
  let obs := (Model.vector (a := a) (Model.requested (p := P a j) ids y)).cell
  have run : m.read 188 [b.base.cell,b.groups.cell,.custom t,.custom r.mix] h =
      some (.present obs,h) := by
    change (Accumulate.execute (base u).cell (groups c.layout).cell (.custom (.index j ids))
      (Accumulate.vec (w.val+1) (Accumulate.widen mix))).map (·,h) = _
    rw [Accumulate.authenticated (j := j) c u ids mix count auth]
    rfl
  have make : m.read 191 [r.value,r.pts,b.answers.cell,.custom r.mix,.custom t,obs] h =
      some ((Model.bundle v y ids).cell,h) := by
    exact congrArg (fun e => some (e,h)) (assemble_head (c := c) len ids y pts mix)
  exact ((JointVM.combine m b h r z child t).pass run).trans
    ((JointVM.got_values m b h r z child t obs).trans
      ((JointVM.make_claims m b h r 0 z child t b.answers obs).pass make))

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

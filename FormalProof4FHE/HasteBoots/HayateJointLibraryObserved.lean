module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryProceed

@[expose] public section
/-! Extension openings supply exactly the requested columns
to the next claim vector. A short opening aborts the return path. -/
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

def columns (b : Inputs (Atom a)) (i : ℕ) (v : View (P a j)) (mix : Atom a) (h : Cursor)
    (z child : Slot a) (ids : (P a j).Draws) : Site (Atom a) Cursor :=
  ⟨131,(state v mix h).sampled b i z child (.custom (.index j ids)),h⟩

def allowed (b : Inputs (Atom a)) (i : ℕ) (v : View (P a j)) (h : Cursor)
    (z child : Slot a) (ids : (P a j).Draws) : Site (Atom a) Cursor :=
  ⟨150,(state v (.rows _ v.rows) h).observed b i z child (.index j ids) (.flag true),h⟩

theorem observations (here : b.round i = Model.round x)
    (len : x.answers.val.length = 2^(P a j).d * (P a j).t)
    (eq : v.answers = x.response (P a j))
    (more : ∀ y t, realizes cfg (assembled b (i+1) v y ids t z child) (cont y t)) :
    realizes cfg (allowed b i v h z child ids)
      (if x.symbols.val.length = (sexticFmt (P a j)).width * (Wire.positions ids).length then
        cont ((sexticFmt (P a j)).observe x.opening ids v.rows) h else .reject) := by
  let w := state v (.rows _ v.rows) h
  let t := Atom.index j ids
  let m := service cfg
  have op : m.read 189 [(b.round i).opening,.custom t,.custom w.mix,.flag false] h =
      some (Model.observed a j (Serialize.opening x) ids v.rows false,h) := by
    rw [here]; rfl
  rw [Model.observed_eq,show Model.format a j false = sexticFmt (P a j) from rfl] at op
  refine leads ((JointVM.opening m b h w i z child t).pass op) ?_
  split
  · let y := (sexticFmt (P a j)).observe x.opening ids v.rows
    let obs := (Model.vector (a := a) (Model.requested (p := P a j) ids y)).cell
    refine leads (JointVM.observed m b h w i z child t obs) ?_
    have make : m.read 191 [w.value,w.pts,(b.round i).answers.cell,.custom w.mix,.custom t,obs] h =
        some ((Model.bundle v y ids).cell,h) := by
      rw [here]
      change (if (P a j).d < 64 then some (Model.assemble a j (Model.scalar v.value)
        (Model.points v.pts).cell (Model.fields x.answers.val).cell v.rows ids
          (Model.vector (Model.requested (p := P a j) ids y)).cell,h) else none) = _
      rw [ite_eq_left (Model.stage_depth a j),Model.assemble_eq x v len eq]
    exact leads ((JointVM.make_claims m b h w (i+1) z child t (b.round i).answers obs).pass make)
      (more y h)
  exact denied (JointVM.short_opening m b h w i z child t)

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

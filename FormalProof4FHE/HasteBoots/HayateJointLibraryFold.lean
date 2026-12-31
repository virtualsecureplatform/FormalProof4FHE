module
public import FormalProof4FHE.HasteBoots.HayateJointLibrarySteps

@[expose] public section
/-! Transfer the residual and the challenge vector into the
next loop iteration. The next round reads its own response. -/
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

variable {pos : ℕ} {pts : Slot a} {res : Residual Goldilocks (P a j)}
    {total : K} {g : List K} {poly : Sextic × Sextic} {ps : List (Sextic × Sextic)}


def phase (b : Inputs (Atom a)) (i : ℕ) (v : View (P a j)) (s : Cursor) :=
  (state v (.rows _ v.rows) s).loop b i s

theorem shrink (layer : b.stage (i+1) = stageAt a k) (child : Model.nextStage j = k)
    (size : (P a j).k = 2^(P a k).d * (P a k).k)
    (len : (P a j).m = (P a k).m + (P a k).d)
    (x : Rust.Round) (z : (P a k).Points) (γ : Fin (P a k).d → K) :
    (machine cfg).leads (folding b i (Model.points z).cell res total (List.ofFn γ) h)
      (phase b (i+1) (Model.childView x z γ total (res.shrink size len γ)) h) := by
  let m := service cfg
  let p := pending (Model.points z).cell res total h
  let arr := Model.coords (a := a) γ
  let u := res.shrink size len γ
  let r := Cell.custom (Atom.residual k u)
  let q := { p with residual := r }
  have folded : m.modify 200 p.residual [.word (b.stage (i+1)).width,arr.cell] h =
      some (.empty,r,h) := by
    rw [layer]
    change Model.changeSlot h (Model.fold (.custom (.residual j res)) (P a k).k
      (Model.coords (a := a) γ).cell) = _
    rw [Model.fold_eq child size len]
    rfl
  have exp : m.read 202 [arr.cell] h = some (.custom (.rows _ γ),h) :=
    Model.expand_coords γ h (Model.stage_depth a k)
  exact ((JointVM.fold m b h p i arr).pass folded).trans
    (((JointVM.expand m b h q i arr).pass exp).trans (JointVM.go m b h q i (.rows _ γ)))

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryFold

@[expose] public section
/-! Absorb the sparse claims, draw coefficients, and execute
the residual update before entering the polynomial loop. -/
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


def pairSum (v : View (P a j)) (y : (P a j).Col → K) (ids : (P a j).Draws)
    (β : (P a j).Coeff ids) : Slot a :=
  .pair (Model.scalar (v.batch y ids β)) (.custom (.coeff j ids β))

def afterValues (cfg : Config a) (h : Cursor) (v : View (P a j))
    (y : (P a j).Col → K) (ids : (P a j).Draws) :=
  h.feed cfg.api.hash [fieldFrame 9 (claimValues (v.sparse y) ids)]

theorem batch_draw (v : View (P a j)) (y : (P a j).Col → K) (ids : (P a j).Draws) :
    let u := afterValues cfg h v y ids
    let t := h.feed cfg.api.hash (batchFrames (v.sparse y) ids)
    (service cfg).modify 193 (tape u) [(Model.bundle v y ids).cell] u =
      (cfg.feed.get ((channel liveRoots a j).coeff ids).read t.state).map
        (fun β => written (pairSum v y ids β) t.ask) := by
  intro u t
  change wrap (tape u) u (Model.batchDraw cfg u (Model.bundle v y ids).cell) = _
  simp only [Model.batchDraw,Model.bundle,Bundle.cell,Cell.field,Model.elements_vector,
    Model.scalar,Model.elem]
  rw [ite_eq_left (claimValues_length _ _),wrap_offer]
  simp only [Model.weighted_eq]
  rfl

theorem reduce_claims {pts : Slot a} {cont : (P a j).Coeff ids → Cursor → Outcome}
    (stage : b.stage i = stageAt a j)
    (more : ∀ β t, realizes cfg ⟨211,JointVM.live
      (pending pts (Model.updated v y ids β) (v.batch y ids β) t) b i,t⟩ (cont β t)) :
    realizes cfg (assembled b i v y ids h pts (.present (b.stage (i+1)).cell))
      (sample cfg.api.hash cfg.feed h (batchFrames (v.sparse y) ids)
        ((channel liveRoots a j).coeff ids).read cont) := by
  let q := Model.bundle v y ids
  let u := afterValues cfg h v y ids
  let w := state v (.rows _ v.rows)
  let m := service cfg
  have first : m.modify 169 (tape h) [.word 9,q.values.cell] h = some (written .empty u) := by
    rw [field]
    simp only [q,Model.bundle,Model.elements_vector]
    rfl
  refine leads ((JointVM.values m b h (w h) i pts q).pass first) ?_
  refine sampled (pack := fun β t => written (pairSum v y ids β) t)
    (JointVM.batch m b u (w u) i pts q) (batch_draw (cfg := cfg) (h := h) v y ids) ?_
  intro β t
  let e := Model.scalar (a := a) (v.batch y ids β)
  let co := Atom.coeff j ids β
  have added : m.modify 194 (w t).residual [q.cell,(b.stage i).cell.field 0,.custom co] t =
      some (.empty,.custom (.residual j (Model.updated v y ids β)),t) := by
    rw [stage]
    change Model.changeSlot t (Model.add (.custom (.residual j v.residual))
      (Model.bundle v y ids).cell ((stageAt a j).cell.field 0) (.custom (.coeff j ids β))) = _
    rw [Model.add_eq]
    rfl
  exact leads ((JointVM.update m b t (w t) i pts q e co).pass added) (more β t)

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

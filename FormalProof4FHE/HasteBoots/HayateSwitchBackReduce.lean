module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackDraw
public import FormalProof4FHE.HasteBoots.HayateSwitchBackBatch
public import FormalProof4FHE.HasteBoots.HayateSwitchBackChild

@[expose] public section
/-! Supply the child commitment, point draw, fields, coefficients
and residual updates from the nonterminal continuation alone. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Model
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Back (Ensures)
variable {c : Config a} {b : Args (Atom a)} {i : ℕ} {h t : Cursor}
variable {root : Digest} {x : Rust.Round} {v : View (P a j)}
    {child pts : Slot a} {ids : (P a j).Draws} {y : (P a j).Col → K}
variable {next : Digest} {u : Rust.Round}

theorem through_batch (stage : b.stage i = stageAt a j)
    {w : (P a j).Coeff ids → Cursor → Outcome}
    (ok : sample c.api.hash c.feed h (batchFrames (v.sparse y) ids)
      ((channel liveRoots a j).coeff ids).read w = .done t)
    (cont : ∀ β s, w β s = .done t → Ensures (engine c) b 175
      ((working pts (updated v y ids β) (v.batch y ids β)).live b i) s t) :
    Ensures (engine c) b 157 ((185,(bundle v y ids).cell)::
      (carry root v).bound b i (.present (b.stage (i+1)).cell) pts) h t := by
  let xs := claimValues (v.sparse y) ids
  let start := h.feed c.api.hash [fieldFrame 9 xs]
  refine Back.claim_fields (x := .empty) (y := tape) (u := start) ?_ ?_
  · change some (Cell.empty,tape,h.feed c.api.hash
      [fieldFrame 9 (elements (vector (a := a) xs).cell)]) = _
    rw [elements_vector]
  change sample c.api.hash c.feed start [Wire.request 5 (1+xs.length)]
      ((channel liveRoots a j).coeff ids).read w = .done t at ok
  obtain ⟨β,s,draw,run⟩ := successful c ok
  refine Back.claim_batch (x := .pair (scalar (v.batch y ids β)) (.custom (.coeff j ids β)))
    (y := tape) (u := s) ?_ ?_
  · change batchDraw c start (bundle v y ids).cell = _
    simp only [batchDraw,bundle,Bundle.cell,Cell.field,elements_vector,scalar,elem]
    rw [ite_eq_left (claimValues_length _ _)]
    rw [draw,weighted_eq]
  refine Back.claim_add (x := .empty) (y := .custom (.residual j (updated v y ids β)))
    (u := s) ?_ (cont β s run)
  rw [stage]
  change changeSlot s (add (.custom (.residual j v.residual)) (bundle v y ids).cell
    ((stageAt a j).cell.field 0) (.custom (.coeff j ids β))) = _
  rw [add_eq]
  rfl

theorem through_child (valid : Valid b) (step : i < b.links)
    (key : b.roots.get i = digest next) (layer : b.stage (i+1) = stageAt a k)
    (here : b.round (i+1) = round u)
    {w : (P a k).Points → Cursor → Outcome}
    (ok : sample c.api.hash c.feed (boundRoot c h next)
      [Wire.request 3 ((P a k).m * (P a k).t)] (channel liveRoots a k).points.read w = .done t)
    (cont : ∀ z s, w z s = .done t → Ensures (engine c) b 117 ((carry root v).bound b i
      (.present (b.stage (i+1)).cell) (points (a := a) (j := k) z).cell) (answered c s u) t) :
    Ensures (engine c) b 99 ((carry root v).live b i) h t := by
  have fit := valid.narrow
  have size := valid.checked.2.2.1
  apply Back.child_more (by rw [valid.limit]; omega) (by omega) step
  apply Back.next_root (by rw [valid.roots]; exact step) key
  refine Back.digest_view (x := digest next) (u := h) rfl ?_
  refine Back.bind_root (x := .empty) (y := tape) (u := boundRoot c h next) rfl ?_
  obtain ⟨z,s,draw,run⟩ := points_done ok
  refine Back.child_points (x := (points (a := a) (j := k) z).cell) (y := tape) (u := s) ?_ ?_
  · rw [layer]
    exact draw
  refine Back.child_answers (by omega) (by omega)
    (x := .empty) (y := tape) (u := answered c s u) ?_ (cont z s run)
  rw [here]
  change some (Cell.empty,tape,s.feed c.api.hash
    [fieldFrame 6 (elements (fields (a := a) u.answers.val).cell)]) = _
  rw [elements_fields]
  rfl

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

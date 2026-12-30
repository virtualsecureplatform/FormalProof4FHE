module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackDecision
public import FormalProof4FHE.HasteBoots.HayateSwitchBackInspect
public import FormalProof4FHE.HasteBoots.HayateSwitchBackChild

@[expose] public section
/-! Reconstruct an accepting last iteration from the corresponding
successful vector call. This includes the last-table transcript frame
before parent opening verification. -/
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
variable {last : List Sextic}

theorem through_last (valid : Valid b) (stage : b.stage i = stageAt a j) (endAt : i = b.links)
    (here : b.round i = round x) (ans : v.answers = x.response (P a j))
    (table : b.last = fields last)
    (ok : Rust.loop c.api c.feed c.coin last (.last (P a j)) (encoding liveRoots a j)
      (channel liveRoots a j) (fmt a j i) root [] x [] v h = .done t) :
    Ensures (engine c) b 99 ((carry root v).live b i) h t := by
  have len : last.length = (P a j).k := by
    have actual := valid.checked.2.2.2.2.1
    rw [table,← endAt,stage] at actual
    exact actual
  have fit : i+1 < 2^64 := endAt.symm ▸ valid.narrow
  apply Back.child_last (by rw [valid.limit,endAt]; omega) fit endAt
  let s := h.feed c.api.hash [fieldFrame 12 (last.map value)]
  refine Back.last_fields (x := .empty) (y := tape) (u := s) ?_ ?_
  · rw [table]
    change some (Cell.empty,tape,h.feed c.api.hash
      [fieldFrame 12 (elements (fields (a := a) last).cell)]) = _
    rw [elements_fields]
  erw [Rust.loop] at ok
  refine through_inspect (valid.answerCount (by omega) stage here)
    stage here ans ok ?_
  intro ids y u pass
  split at pass
  · rename_i good
    cases pass
    exact through_terminal stage table len good
  contradiction

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

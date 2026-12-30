module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameDecision

@[expose] public section
/-! Refine the entire last iteration to the vector verifier. The
terminal table is absorbed before indices are drawn. Acceptance
fixes both the verifier outcome and its final cursor. -/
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
variable {c : Config a} {b : Args (Atom a)} {i : ℕ} {h t : Cursor}
variable {root : Digest} {x : Rust.Round} {v : View (P a j)}
    {child pts : Slot a} {ids : (P a j).Draws} {y : (P a j).Col → K}
variable {last : List Sextic}

theorem absorb_fields {tag : ℕ} {x z u : Slot a} {s : Cursor}
    (ok : (engine c).modify 21 tape [.word tag,x] h = some (z,u,s)) :
    z = .empty ∧ u = tape ∧
      s = h.feed c.api.hash [fieldFrame (Fin.ofNat 256 tag) (elements x)] := by
  change some (Cell.empty,tape,h.feed c.api.hash
    [fieldFrame (Fin.ofNat 256 tag) (elements x)]) = some (z,u,s) at ok
  cases ok
  exact ⟨rfl,rfl,rfl⟩

theorem last_step (valid : Valid b) (stage : b.stage i = stageAt a j) (endAt : i = b.links)
    (here : b.round i = round x) (ans : v.answers = x.response (P a j))
    (table : b.last = fields last)
    (ok : Active (engine c) b 99 ((carry root v).live b i) h t) :
    Rust.loop c.api c.feed c.coin last (.last (P a j)) (encoding liveRoots a j)
      (channel liveRoots a j) (fmt a j i) root [] x [] v h = .done t := by
  have len : last.length = (P a j).k := by
    have actual := valid.checked.2.2.2.2.1
    rw [table,← endAt,stage] at actual
    exact actual
  have fit : i+1 < 2^64 := endAt.symm ▸ valid.narrow
  have tail := child_last ok (by rw [valid.limit,endAt]; omega) fit endAt
  obtain ⟨z,u,s,call,more⟩ := last_fields tail
  rw [table] at call
  obtain ⟨rfl,rfl,hs⟩ := absorb_fields call
  rw [elements_fields] at hs
  subst s
  have run : Active (engine c) b 117 ((carry root v).bound b i .absent emptyPoints)
      (h.feed c.api.hash [fieldFrame 12 (last.map value)]) t := more
  obtain ⟨ids,y,w,openEq,got⟩ := inspect_layer (valid.answerCount (by omega) stage here)
    stage here ans run
  obtain ⟨check,rfl⟩ := terminal stage table len got
  erw [Rust.loop]
  erw [openEq]
  exact ite_eq_left check

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackDraw

@[expose] public section
/-! Recover an accepted execution of the parent checks from a
successful continuation. The draw, authenticated keys and returned
column vector are derived from the evaluator result. -/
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

theorem through_inspect (count : x.answers.val.length = 2^(P a j).d * (P a j).t)
    (stage : b.stage i = stageAt a j) (here : b.round i = round x)
    (ans : v.answers = x.response (P a j))
    {w : (P a j).Draws → ((P a j).Col → K) → Cursor → Outcome}
    (ok : sample c.api.hash c.feed h [Wire.request 4 (P a j).count]
      (channel liveRoots a j).ids.read (fun is s =>
        Rust.inspect c.api (fmt a j i) root x v.rows is s (w is)) = .done t)
    (cont : ∀ ids y u, w ids y u = .done t → Ensures (engine c) b 157
      ((185,(bundle v y ids).cell)::(carry root v).bound b i child pts) u t) :
    Ensures (engine c) b 117 ((carry root v).bound b i child pts) h t := by
  obtain ⟨ids,s,draw,op⟩ := indices_done ok
  refine Back.parent_indices (x := .custom (.index j ids)) (y := tape) (u := s) ?_ ?_
  · rw [stage]
    exact draw
  change Ensures (engine c) b 121 ((carry root v).selected b i child pts (.index j ids)) s t
  simp only [Rust.inspect] at op
  split at op
  · contradiction
  rename_i keys got
  split at op
  case isFalse => contradiction
  rename_i len
  let g := s.record keys
  let y := (fmt a j i).observe x.opening ids v.rows
  let vals := (vector (a := a) (requested (p := P a j) ids y)).cell
  refine Back.authenticate (u := g) ?_ ?_
  · rw [stage,here]
    change (if stageKey (stageAt a j).cell = some j then
      some (auth c.api a j (Serialize.opening x) root ids (decide (i = 0)) s) else none) =
      some (.flag true,g)
    unfold fmt at got
    rw [ite_eq_left (key j),auth,Serialize.opening_eq,got]
  refine Back.read_symbols (x := .present vals) (u := g) ?_ ?_
  · rw [here]
    change some (observed a j (Serialize.opening x) ids v.rows (decide (i = 0)),g) = some (.present vals,g)
    unfold fmt at len
    rw [observed_eq,ite_eq_left len]
    rfl
  refine Back.claims ?_ (cont ids y g op)
  rw [here]
  change (if (P a j).d < 64 then some (assemble a j (scalar v.value) (points v.pts).cell
    (fields x.answers.val).cell v.rows ids (vector (requested (p := P a j) ids y)).cell,g)
    else none) = _
  rw [ite_eq_left (stage_depth a j)]
  exact congrArg (fun cell => some (cell,g)) (assemble_eq x v count ans ids y)

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackLoop
public import FormalProof4FHE.HasteBoots.HayateSwitchBackStart

@[expose] public section
/-! Recover the first view and both header draws before entering
the iterator. Only the normal checked dimensions are used. -/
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
variable {rest : SetupTail} {arg : Rust.Public} {pf : Rust.Proof} {x : Rust.Round}

theorem through_seed (arg : Rust.Public) (x : Rust.Round) (valid : Valid b)
    (stage : b.stage 0 = stageAt a c.top)
    (root : b.root = digest arg.root) (targets : b.targets = fields arg.targets)
    (ws : b.weights = fields arg.weights)
    (z : (P a c.top).Points) (γ : Fin (P a c.top).d → K)
    (tail : Ensures (engine c) b 99
      ((carry arg.root (firstView (a := a) c.top arg x z γ)).live b 0) h t) :
    Ensures (engine c) b 83 [(69,tape),(74,(points (a := a) (j := c.top) z).cell),
      (85,.custom (.rows (P a c.top).d γ))] h t := by
  have len : arg.targets.length = 2^(P a c.top).d := by
    have eq := valid.checked.1
    rw [stage,targets] at eq
    exact eq
  refine Back.first_dot (x := scalar (Rust.firstValue γ arg.targets)) (u := h) ?_ ?_
  · rw [targets]
    change some (scalar (a := a) (dotRows γ (elements (fields (a := a) arg.targets).cell)),h) = _
    rw [elements_fields,dotTargets _ _ len]
  refine Back.first_residual (u := h) (x := .custom (.residual c.top (Residual.start Goldilocks
    (Rust.elems (P a c.top).k arg.weights)))) ?_ ?_
  · rw [ws]
    change some (initResidual c.top (fields arg.weights).cell,h) = _
    rw [initResidual,elements_fields]
    rfl
  apply Back.first_loop
  rw [root]
  exact tail

theorem through_rows {z : Slot a} (stage : b.stage 0 = stageAt a c.top)
    {w : (Fin (P a c.top).d → K) → Cursor → Outcome}
    (ok : Replay.rows c.api.hash c.feed h (P a c.top).d c.head w = .done t)
    (cont : ∀ γ s, w γ s = .done t → Ensures (engine c) b 83 [(69,tape),(74,z),
      (85,.custom (.rows (P a c.top).d γ))] s t) :
    Ensures (engine c) b 72 [(69,tape),(74,z)] h t := by
  obtain ⟨γ,s,op,done⟩ := head_done ok
  refine Back.first_draw (by rw [stage]; exact pow_ne_zero _ (by decide))
    (y := (coords γ).cell) (next := tape) (u := s) ?_ ?_
  · have lg : (b.stage 0).rows.log2 = (P a c.top).d := by rw [stage]; exact Nat.log2_two_pow
    rw [lg]
    change (if (P a c.top).d = (P a c.top).d then drawHead c h (P a c.top).d c.head
      else none) = _
    rw [ite_eq_left rfl,op]
  refine Back.first_eq ?_ (cont γ s done)
  change some (Cell.custom (rowFrom (a := a) (elements (coords (a := a) γ).cell)),s) = _
  rw [elements_coords,rowFrom_eq]

theorem through_head (valid : Valid b) (stage : b.stage 0 = stageAt a c.top)
    (here : b.round 0 = round x)
    {w : (P a c.top).Points → Cursor → Outcome}
    (ok : sample c.api.hash c.feed h [Wire.request 3 ((P a c.top).m*(P a c.top).t)]
      (channel liveRoots a c.top).points.read w = .done t)
    (cont : ∀ z s, w z s = .done t → Ensures (engine c) b 72
      [(69,tape),(74,(points (a := a) (j := c.top) z).cell)] (answered c s x) t) :
    Ensures (engine c) b 54 [(69,tape)] h t := by
  obtain ⟨z,s,op,done⟩ := points_done ok
  refine Back.first_points (y := (points (a := a) (j := c.top) z).cell)
    (next := tape) (u := s) ?_ ?_
  · rw [stage]
    exact op
  refine Back.first_answers (by rw [valid.checked.2.2.1]; omega)
    (y := .empty) (next := tape) (u := answered c s x) ?_ (cont z s done)
  rw [here]
  change some (Cell.empty,tape,s.feed c.api.hash
    [fieldFrame 6 (elements (fields (a := a) x.answers.val).cell)]) = _
  rw [elements_fields]
  rfl

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

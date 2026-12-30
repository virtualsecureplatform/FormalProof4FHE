module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackSteps
public import FormalProof4FHE.HasteBoots.HayateSwitchBackFold

@[expose] public section
/-! Lift the child-layer continuation through the root lookup, row
table and residual fold, and then through all actual polynomials. -/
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
variable {pos : ℕ} {pts : Slot a} {r : Residual Goldilocks (P a j)}
    {sum : K} {g : List K} {poly : Sextic × Sextic} {ps : List (Sextic × Sextic)}
variable {next : Digest} {u : Rust.Round} {z : (P a k).Points} {γ : Fin (P a k).d → K}

theorem through_shrink (valid : Valid b) (step : i < b.links) (layer : b.stage (i+1) = stageAt a k)
    (key : b.roots.get i = digest next) (child : nextStage j = k)
    (size : (P a j).k = 2^(P a k).d * (P a k).k)
    (len : (P a j).m = (P a k).m + (P a k).d)
    (tail : Ensures (engine c) b 99
      ((carry next (childView u z γ sum (r.shrink size len γ))).live b (i+1)) h t) :
    Ensures (engine c) b 193 ((working (points z).cell r sum).acc b i (coords γ)) h t := by
  refine Back.residual_fold (x := .empty) (u := h)
    (y := .custom (.residual k (r.shrink size len γ))) ?_ ?_
  · rw [layer]
    change changeSlot h (fold (.custom (.residual j r)) (P a k).k
      (coords (a := a) γ).cell) = _
    rw [fold_eq child size len]
    rfl
  refine Back.child_rows (x := .custom (.rows (P a k).d γ)) (u := h) ?_ ?_
  · change some (Cell.custom (rowFrom (a := a) (elements (coords (a := a) γ).cell)),h) = _
    rw [elements_coords,rowFrom_eq]
  exact Back.advance_child (by rw [valid.roots]; exact step) key tail

theorem through_polys (valid : Valid b) (step : i < b.links) (layer : b.stage (i+1) = stageAt a k)
    (here : b.round (i+1) = round u)
    {w : (Fin (P a k).d → K) → K → Cursor → Outcome}
    (ok : Rust.steps c.api c.feed c.coin (P a k).d u.polys.val h sum w = .done t)
    (cont : ∀ γ v s, w γ v s = .done t → Ensures (engine c) b 193
      ((working pts r v).acc b i (coords γ)) s t) :
    Ensures (engine c) b 175 ((working pts r sum).live b i) h t := by
  have size := valid.checked.2.2.1
  have narrow := valid.narrow
  apply Back.prepare_polys (by omega) (by omega)
  have full := valid.polyCount step layer
  have len : u.polys.val.length = (P a k).d := by
    rw [Args.polys,here] at full
    exact full
  have entry (n : ℕ) (p : Sextic × Sextic) (eq : u.polys.val[n]? = some p) :
      (b.polys i).get (0+n) = .vector 2 (pair p) := by
    rw [Args.polys,here,Nat.zero_add]
    exact ofList_get (fun q => .vector 2 (pair q)) _ eq
  exact through_steps (g := []) len (full.trans (Nat.zero_add _).symm) entry ok cont

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

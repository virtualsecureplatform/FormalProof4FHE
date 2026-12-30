module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameSteps

@[expose] public section
/-! Load the child round polynomials and close the fold. The proof
uses the preflight size, both layout identities, and the same root slot
previously bound to the transcript. The cursor is unchanged by the
residual and equality-vector operations. -/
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
variable {pos : ℕ} {pts : Slot a} {r : Residual Goldilocks (P a j)}
    {sum : K} {g : List K} {poly : Sextic × Sextic} {ps : List (Sextic × Sextic)}
variable {next : Digest} {u : Rust.Round} {z : (P a k).Points} {γ : Fin (P a k).d → K}

theorem run_polys (valid : Valid b) (step : i < b.links) (layer : b.stage (i+1) = stageAt a k)
    (here : b.round (i+1) = round u)
    (ok : Active (engine c) b 175 ((working pts r sum).live b i) h t) :
    ∃ γ v s,
      (∀ w, Rust.steps c.api c.feed c.coin (P a k).d u.polys.val h sum w = w γ v s) ∧
      Active (engine c) b 193 ((working pts r v).acc b i (coords γ)) s t := by
  have size := valid.checked.2.2.1
  have narrow := valid.narrow
  have start := prepare_polys ok (by omega) (by omega)
  have full := valid.polyCount step layer
  have len : u.polys.val.length = (P a k).d := by
    rw [Args.polys,here] at full
    exact full
  have entry (n : ℕ) (p : Sextic × Sextic) (eq : u.polys.val[n]? = some p) :
      (b.polys i).get (0+n) = .vector 2 (pair p) := by
    rw [Args.polys,here,Nat.zero_add]
    exact ofList_get (fun q => .vector 2 (pair q)) _ eq
  exact all_polys (g := []) len (full.trans (Nat.zero_add _).symm) entry start

def childView (u : Rust.Round) (z : (P a k).Points) (γ : Fin (P a k).d → K)
    (sum : K) (res : Residual Goldilocks (P a k)) : View (P a k) :=
  ⟨z,u.response (P a k),γ,sum,res⟩

theorem shrink (valid : Valid b) (step : i < b.links) (layer : b.stage (i+1) = stageAt a k)
    (key : b.roots.get i = digest next) (child : nextStage j = k)
    (size : (P a j).k = 2^(P a k).d * (P a k).k)
    (len : (P a j).m = (P a k).m + (P a k).d)
    (ok : Active (engine c) b 193
      ((working (points z).cell r sum).acc b i (coords γ)) h t) (u : Rust.Round) :
    Active (engine c) b 99
      ((carry next (childView u z γ sum (r.shrink size len γ))).live b (i+1)) h t := by
  obtain ⟨x,q,s,call,more⟩ := residual_fold ok
  rw [layer] at call
  change changeSlot h (fold (.custom (.residual j r)) (P a k).k
    (coords (a := a) γ).cell) = some (x,q,s) at call
  rw [fold_eq child size len,changeSlot,Option.map_some] at call
  cases call
  obtain ⟨rows,s,call,more⟩ := child_rows more
  change some (Cell.custom (rowFrom (a := a) (elements (coords (a := a) γ).cell)),h) =
    some (rows,s) at call
  rw [elements_coords,rowFrom_eq] at call
  cases call
  exact advance_child more (by rw [valid.roots]; exact step) key

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

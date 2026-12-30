module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackReturn
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameRefinement

@[expose] public section
/-! Every typed end test that succeeds passes the release dot
comparisons and the entire zip, then returns true with the same cursor.
The equations supply the comparisons at each concrete offset. -/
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

theorem read_refl (c : Config a) (h : Cursor) (x : K) :
    (engine c).read 40 [scalar x,scalar x] h = some (.flag false,h) := by
  change some (Cell.flag (X := Atom a) (decide (x ≠ x)),h) = _
  simp

theorem through_point (table : b.last = fields last) (len : last.length = (P a j).k)
    (l : Fin (P a j).t)
    (eq : View.atPoint (p := P a j) (v.pts l) (Rust.elems (P a j).k last) =
        collapse v.rows v.answers l)
    (tail : Ensures (engine c) b 198 ((bundle v y ids).each b i (l.val+1)) h t) :
    Ensures (engine c) b 198 ((bundle v y ids).each b i l.val) h t := by
  apply Back.take_point (by rw [bundle_count]; exact l.isLt)
  refine Back.point_eq (x := .custom (.rows (P a j).m (v.pts l))) (u := h)
    (coord_at v.pts l) (bundle_values v y ids l) ?_ ?_
  · change some (Cell.custom (rowFrom (a := a) (elements (coords (a := a) (v.pts l)).cell)),h) = _
    rw [elements_coords,rowFrom_eq]
  refine Back.point_dot (x := scalar (collapse v.rows v.answers l)) (u := h) ?_ ?_
  · rw [table]
    change some (scalar (a := a) (dotRows (v.pts l) (elements (fields (a := a) last).cell)),h) = _
    rw [elements_fields,dotPoint _ _ len,eq]
  exact Back.point_check (read_refl _ _ _) tail

theorem through_terminal (stage : b.stage i = stageAt a j) (table : b.last = fields last)
    (len : last.length = (P a j).k)
    (ok : v.endTest (encoding liveRoots a j) y ids (Rust.elems (P a j).k last)) :
    Ensures (engine c) b 157
      ((185,(bundle v y ids).cell)::(carry root v).bound b i .absent pts) t t := by
  obtain ⟨weight,atPts,cols⟩ := ok
  have done : Ensures (engine c) b 205 ((bundle v y ids).final b i) t t := by
    refine Back.final_all (y := extent (.word 6)) ?_
    change (lanes 6 ((bundle v y ids).capture b i)).map
      (fun b => (Cell.flag b,extent (.word 6),t)) = some (.flag true,extent (.word 6),t)
    rw [lanes_eq b i stage last table len, (columns_iff _ _ _ v y).mpr cols]
    rfl
  have each (n : ℕ) (lt : n ≤ (P a j).t) :
      Ensures (engine c) b 198 ((bundle v y ids).each b i n) t t := by
    induction lt using Nat.decreasingInduction with
    | self =>
      have start := Back.end_points done
      rwa [bundle_count] at start
    | of_succ n lt ih => exact through_point table len ⟨n,lt⟩ (atPts _) ih
  refine Back.residual_finish
    (x := .custom (.weights (P a j).k v.residual.finish)) (u := t) rfl ?_
  refine Back.final_dot (x := scalar v.value) (u := t) ?_ ?_
  · rw [table]
    change some (scalar (a := a) (dot v.residual.finish
      (Rust.takeN (P a j).k 0 (elements (fields (a := a) last).cell))),t) = _
    rw [elements_fields]
    exact congrArg (fun x => some (scalar x,t)) weight
  exact Back.final_check (read_refl _ _ _) (each 0 (Nat.zero_le _))

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

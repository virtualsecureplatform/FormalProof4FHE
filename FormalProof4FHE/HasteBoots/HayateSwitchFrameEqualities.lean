module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameInspect

@[expose] public section
/-! The negative inequality branches of the two dot tests give
the scalar equation and the equation at each actual point. Both
comparisons preserve the cursor, including the hash log. -/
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

theorem read_same {u w : K}
    (eq : (engine c).read 40 [scalar u,scalar w] h = some (.flag false,t)) :
    u = w ∧ h = t := by
  change some (Cell.flag (X := Atom a) (decide (u ≠ w)),h) = some (.flag false,t) at eq
  simpa using eq

theorem end_weight (table : b.last = fields last) (len : last.length = (P a j).k)
    (ok : Active (engine c) b 157
      ((185,(bundle v y ids).cell)::(carry root v).bound b i .absent pts) h t) :
    dot v.residual.finish (Rust.elems (P a j).k last) = v.value ∧
    Active (engine c) b 198 ((bundle v y ids).each b i 0) h t := by
  obtain ⟨w,s,op,more⟩ := residual_finish ok
  change some (Cell.custom (Atom.weights (P a j).k v.residual.finish),h) = some (w,s) at op
  cases op
  obtain ⟨z,s,op,more⟩ := final_dot more
  rw [table] at op
  change (dotExt (.custom (.weights _ v.residual.finish))
    (fields (a := a) last).cell).map (·,h) = some (z,s) at op
  rw [weight_run (j := j) _ _ len,Option.map_some] at op
  cases op
  obtain ⟨s,eq,more⟩ := final_check more
  obtain ⟨same,rfl⟩ := read_same eq
  exact ⟨same,more⟩

theorem end_point (table : b.last = fields last) (len : last.length = (P a j).k)
    (l : Fin (P a j).t)
    (ok : Active (engine c) b 198 ((bundle v y ids).each b i l) h t) :
    View.atPoint (p := P a j) (v.pts l) (Rust.elems (P a j).k last) =
        collapse v.rows v.answers l ∧
    Active (engine c) b 198 ((bundle v y ids).each b i (l.val+1)) h t := by
  have step := take_point ok (by rw [bundle_count]; exact l.isLt)
  obtain ⟨r,s,op,more⟩ := point_eq step (coord_at v.pts l) (bundle_values v y ids l)
  change expand (coords (a := a) (v.pts l)).cell h =
    some (r,s) at op
  rw [expand_coords _ _ (stage_dimension a j)] at op
  cases op
  obtain ⟨z,s,op,more⟩ := point_dot more
  rw [table] at op
  change (dotExt (.custom (.rows _ (v.pts l))) (fields (a := a) last).cell).map (·,h) =
    some (z,s) at op
  rw [point_run (j := j) _ _ len,Option.map_some] at op
  cases op
  obtain ⟨s,eq,more⟩ := point_check more
  obtain ⟨same,rfl⟩ := read_same eq
  exact ⟨same,more⟩

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

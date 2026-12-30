module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameEqualities

@[expose] public section
/-! The accepted last branch entails the entire mathematical end test
for the submitted final table. Point iteration reaches exactly the
point count. The call to all sees the suffix of column values. -/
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

theorem terminal (stage : b.stage i = stageAt a j)
    (table : b.last = fields last) (len : last.length = (P a j).k)
    (ok : Active (engine c) b 157
      ((185,(bundle v y ids).cell)::(carry root v).bound b i .absent pts) h t) :
    v.endTest (encoding liveRoots a j) y ids (Rust.elems (P a j).k last) ∧ h = t := by
  obtain ⟨w,start⟩ := end_weight table len ok
  have each : ∀ l, l ≤ (P a j).t →
      Active (engine c) b 198 ((bundle v y ids).each b i l) h t := by
    intro l bound
    induction l with
    | zero => exact start
    | succ l ih => exact (end_point table len ⟨l,bound⟩ (ih (by omega))).2
  have reach := end_points (q := bundle v y ids) (a := b) (i := i) (h := h)
    (srv := engine c) (t := t) (by rw [bundle_count]; exact each _ le_rfl)
  obtain ⟨r,call⟩ := final_all reach
  change (lanes 6 ((bundle v y ids).capture b i)).map
    (fun b => (Cell.flag b,extent (.word 6),h)) = some (.flag true,r,t) at call
  rw [lanes_eq b i stage last table len,Option.map_some,Option.some.injEq,
    Prod.mk.injEq,Cell.flag.injEq,Prod.mk.injEq] at call
  exact ⟨⟨w,fun l => (end_point table len l (each _ l.isLt.le)).1,
    (columns_iff _ _ _ v y).mp call.1⟩,call.2.2⟩

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

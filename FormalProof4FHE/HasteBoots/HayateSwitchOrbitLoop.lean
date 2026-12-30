module
public import FormalProof4FHE.HasteBoots.HayateSwitchOrbitApply

@[expose] public section
/-! One iteration of the projected dot product. Each successful next
consumes one indexed weight and the final next returns None. -/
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

namespace Orbit
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}
variable (q : Work p) (x : Goldilocks)
attribute [local irreducible] window

def Work.item (u : Fin q.enc.width) :=
  Cell.present (Cell.pair (.word u.val) (.custom (q.enc.a q.i u)))

def Work.column (u : ℕ) : p.Col :=
  ⟨(q.i.val+1+u) % p.n,Nat.mod_lt _ p.pos⟩

def Work.gathered (u : Fin q.enc.width) (x : Goldilocks) :=
  q.frame 18 (u.val+1) x [(27,.ptr 10),(29,.custom (q.enc.a q.i u)),
    (30,.custom (q.f (q.column u.val)))]

theorem advance (u : Fin q.enc.width) :
    Path (q.loop u x) 1 (q.next (u.val+1) x (q.item u)) := by
  intro b
  let m := (q.loop u x).before vm Code.applyRow b 0
  let f := enumerate (cells (q.enc.a q.i))
  change Code.Entry.has _ (Code.resume 20 13
    (if u.val < q.enc.width then some (.present (f u),m.write 19 (.iter q.enc.width f (u.val+1)))
     else some (.absent,m)))
  rw [ite_eq_left u.isLt,show f u = .pair (.word u) (.custom (q.enc.a q.i u)) by
    unfold f enumerate
    rw [cells_eq]]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem gather (ok : Fits q.enc) (u : Fin q.enc.width) :
    Path (q.next (u.val+1) x (q.item u)) 3 (q.gathered u x) := by
  intro b
  let m := (q.next (u.val+1) x (q.item u)).before vm Code.applyRow b 2
  change Code.Entry.has _ (Code.resume 30 18
    ((atValue (vec q.f) (masked p.n q.i u)).map (·,m)))
  rw [masked_eq ok,show (q.i.val + 1 + u.val) % p.n = (q.column u).val from rfl,atValue_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem iteration (ok : Fits q.enc) (u : Fin q.enc.width) :
    Path (q.loop u x) 7 (q.loop (u.val+1) (x + q.enc.a q.i u * q.f (q.column u))) := by
  refine ((advance q x u).trans (gather q x ok u)).trans (k := 3) ?_
  exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem exhausted : Code.Total vm Code.applyRow (q.loop q.enc.width x) 4
    (fun v _ => v = .custom x) := by
  have step : Path (q.loop q.enc.width x) 1 (q.next q.enc.width x .absent) := by
    intro b
    let m := (q.loop q.enc.width x).before vm Code.applyRow b 0
    let f := enumerate (cells (q.enc.a q.i))
    change Code.Entry.has _ (Code.resume 20 13
      (if q.enc.width < q.enc.width then some (.present (f q.enc.width),
        m.write 19 (.iter q.enc.width f (q.enc.width+1))) else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact (Code.Total.returned (n := 3) (v := .custom x) (s := ()) (fun _ => rfl) rfl).after
    step le_rfl

end Orbit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

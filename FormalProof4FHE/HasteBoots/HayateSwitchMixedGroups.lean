module
public import FormalProof4FHE.HasteBoots.HayateSwitchMixedLoad

@[expose] public section
/-! Execute the complete vector prefix and build the scalar output
using the captured arrays and the two captured reduction constants.
The suffix starts at eight times the original number of groups. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Packed
open NativeFields NativeFieldRepresentation
open HayateGoldSix HayateGoldSix.Simd

open Wire (Sextic value)
open Tile (Rows row rows iter)

namespace Mixed
open Source.Code (Entry Path Total)

namespace Task
variable (t : Task)

def endGroups (s : Limbs) : Entry Reg Unit :=
  ⟨24,(16,low s)::(18,middle s)::(20,high s)::t.common,()⟩

def rest (i : ℕ) (y : Sextic) : Entry Reg Unit :=
  ⟨35,[(1,rows t.n t.a),(2,scalars t.m t.x),(75,row y),(87,iter i t.limit)],()⟩

theorem exit (s : Limbs) :
    Path vm body (t.loop t.groups s) 2 (t.endGroups s) := by
  intro bank
  let e := t.loop t.groups s
  let m := e.before vm body bank 0
  have h : vm.run body (e.start bank) 1 = Code.resume 29 23
      (if t.groups < t.groups then some (.present (.word t.groups),
        m.write 28 (iter (t.groups+1) t.groups)) else some (.absent,m)) := rfl
  rw [ite_eq_right (lt_irrefl t.groups)] at h
  rw [show 2 = 1+1 from rfl,Machine.run_add,h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] generate

theorem finish (s : Limbs) (fit : t.limit < 2^34) :
    Path vm body (t.endGroups s) 3 (t.rest (t.groups*8) (output s)) := by
  intro bank
  let e := t.endGroups s
  let m := e.before vm body bank 0
  have cap : m.slots 76 = closure s := by
    change Cell.data 0 _ = Cell.data 0 _
    congr 1
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | _+5 => rfl
  have h : vm.run body (e.start bank) 1 = Code.resume 75 28
      ((generate (m.slots 76)).map (·,m)) := rfl
  rw [cap,generate_run] at h
  rw [show 3 = 1+2 from rfl,Machine.run_add,h]
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  change iter ((t.groups*8)%2^64) t.limit = iter (t.groups*8) t.limit
  have bound := t.groups_fit fit
  rw [Nat.mod_eq_of_lt (by omega)]

theorem oneGroup (i : ℕ) :
    t.upto (i*8) + ∑ k : Lane,
        term (lane (columns t.a (i*8)) k) (block t.x (i*8) k) = t.upto (i*8+8) :=
  Tile.eight t.atIndex (i*8)

theorem init : Path vm body (t.loop 0 zero) 0 (t.loop 0 zero) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] Machine.run

theorem through (d : ℕ) (le : d ≤ t.groups) (fit : t.limit < 2^34) :
    ∃ s v, Path vm body (t.loop 0 zero) (d*61) (t.loop d s) ∧
      Holds s d v ∧ ∑ i, v i = t.upto (d*8) := by
  have small := t.groups_fit fit
  induction d with
  | zero =>
    refine ⟨zero,fun _ => 0,t.init,zero_ok,?_⟩
    simp [upto]
  | succ d ih =>
    obtain ⟨s,v,r,h,hv⟩ := ih (by omega)
    have next := h.next (by omega) (columns t.a (d*8)) (block t.x (d*8))
    rw [Nat.succ_mul,Nat.succ_mul]
    refine ⟨_,_,r.trans (t.group d s le fit),next,?_⟩
    rw [Finset.sum_add_distrib,hv,t.oneGroup]

theorem vector (fit : t.limit < 2^34) :
    ∃ y, Path vm body (t.loop 0 zero) (t.groups*61+5) (t.rest (t.groups*8) y) ∧
      value y = t.upto (t.groups*8) := by
  obtain ⟨s,v,r,h,hv⟩ := t.through t.groups le_rfl fit
  exact ⟨_,r.trans ((t.exit s).trans (t.finish s fit)),(h.output (t.groups_fit fit)).trans hv⟩

end Task

end Mixed

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

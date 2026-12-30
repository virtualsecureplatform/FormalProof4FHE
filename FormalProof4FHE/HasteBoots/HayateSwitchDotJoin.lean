module
public import FormalProof4FHE.HasteBoots.HayateSwitchDotTile

@[expose] public section
/-! The first completed tile replaces the initial zero vector. Later
tiles call the extracted extension addition before the next test. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

namespace Dot
open Source.Code (Entry Path Total)

namespace Task
variable (t : Task) (start last : ℕ) (acc : V)

def join (a b : Sextic) : Entry Unit Unit :=
  {t.done start last (row a) b with pc := 29}

theorem first (y : Sextic) :
    Path vm body (t.done 0 last acc y) 3 (t.outer last (row y)) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem more (a b : Sextic) (ne : start ≠ 0) :
    Path vm body (t.done start last (row a) b) 1 (t.join start last a b) := by
  intro bank
  let m := (t.done start last (row a) b).before vm body bank 0
  change Entry.has _ (.atBlock (if decide (start = 0) then 28 else 29) m)
  rw [decide_eq_false ne]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem combine (a b : Sextic) :
    Path vm body (t.join start last a b) 3 (t.outer last (row (addRow a b))) := by
  intro bank
  let e := t.join start last a b
  let m := e.before vm body bank 0
  have h : vm.run body (e.start bank) 1 =
      Code.resume 43 34 ((sumRows (row a) (row b)).map (·,m)) := by rfl
  rw [sumRows_run] at h
  rw [show 3 = 1+2 from rfl,Machine.run_add,h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def Correct (i : ℕ) (x : V) :=
  (i = 0 ∧ x = initialRow) ∨ ∃ z, x = row z ∧ value z = t.upto i

theorem init : t.Correct 0 initialRow := Or.inl ⟨rfl,rfl⟩

attribute [local irreducible] Machine.run

theorem tile (positive : start < t.limit) (fit : t.limit ≤ 2^63) (h : t.Correct start acc) :
    ∃ y c, t.Correct (t.next start) y ∧ c ≤ 18 * (t.next start - start) ∧
      Path vm body (t.outer start acc) c (t.outer (t.next start) y) := by
  let j := t.next start
  have hj : start < j ∧ j ≤ t.limit ∧ j-start ≤ 2^20 := by unfold j next; omega
  obtain ⟨s,r,p⟩ := t.loop start j acc (j-start) (by omega) hj.2.2 hj.2.1
  rw [Nat.add_sub_of_le hj.1.le] at r p
  have v := p.output hj.2.2
  have path := ((t.beginTile start acc positive fit).trans r).trans (t.finish start j acc s)
  by_cases z : start = 0
  · have hv : value (output s) = t.upto j := by
      rw [v,z]
      simp [upto]
    have f : Path vm body (t.done start j acc (output s)) 3 (t.outer j (row (output s))) := by
      rw [z]
      exact t.first j acc (output s)
    refine ⟨_,_,?_,?_,path.trans f⟩
    · exact Or.inr ⟨_,rfl,hv⟩
    · change _ ≤ 18 * (j-start)
      omega
  · obtain ⟨a,rfl,ha⟩ := h.resolve_left (fun h => z h.1)
    have c := (t.more start j a (output s) z).trans (t.combine start j a (output s))
    refine ⟨_,_,?_,?_,path.trans c⟩
    · refine Or.inr ⟨_,rfl,?_⟩
      rw [addRow_value,v,ha,add_sub_cancel]
    · change _ ≤ 18 * (j-start)
      omega

end Task

end Dot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

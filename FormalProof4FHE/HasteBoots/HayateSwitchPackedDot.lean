module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedTail

@[expose] public section
/-! Normal execution of ext6_dot_avx512 on arbitrary raw slices.
The proof covers zero length, both length orders, the exact tile
boundary and each possible scalar remainder. The step budget is an
upper bound for this evaluator, independent of the field elements. -/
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
namespace Tile
open Source.Code (Entry Path Total)

namespace Task
variable (t : Task)

def steps (n : ℕ) := 8*n + 47

def run : Option Sextic :=
  (Code.evaluate (engine actual) body (9+steps t.main) t.args).map Output.unpackRow

attribute [local irreducible] Machine.run

theorem tile (i : ℕ) (x : Sextic) (lt : i < t.main) (aligned : i % 8 = 0)
    (fit : t.limit ≤ 2^63) (ok : value x = t.upto i) :
    ∃ y c, value y = t.upto (t.next i) ∧ c ≤ 8*(t.next i-i) ∧
      Path vm body (t.outer i x) c (t.outer (t.next i) y) := by
  obtain ⟨_,le,cap,dvd⟩ := t.begins lt aligned
  let d := (t.next i-i)/8
  have e : i+d*8 = t.next i := by unfold d; omega
  obtain ⟨y,run,add⟩ := t.part i (t.next i) x d e (by omega) (le.trans t.main_le) fit
  refine ⟨_,_,?_,?_,((t.beginTile i x lt fit).trans run).trans (t.joined (t.next i) x y)⟩
  · rw [Arithmetic.addRow_value,ok,add]
  · omega

theorem all (i : ℕ) (x : Sextic) (le : i ≤ t.main) (aligned : i % 8 = 0)
    (fit : t.limit ≤ 2^63) (ok : value x = t.upto i) :
    Total vm body (t.outer i x) (steps (t.main-i))
      (fun v _ => value (Output.unpackRow v) = t.upto t.limit) := by
  rcases le.eq_or_lt with rfl | lt
  · rw [Nat.sub_self]
    exact t.exit x fit ok
  · obtain ⟨y,c,hv,cost,run⟩ := t.tile i x lt aligned fit ok
    obtain ⟨g,l,_,mod⟩ := t.begins lt aligned
    exact (all (t.next i) y l (by omega) fit hv).after run (by unfold steps; omega)
termination_by t.main-i
decreasing_by omega

theorem run_value (fit : t.limit ≤ 2^63) :
    ∃ y, t.run = some y ∧ value y = t.upto t.limit := by
  have z : value zero = t.upto 0 := by simp [zero_value,upto]
  obtain ⟨v,s,r,h⟩ := (t.all 0 zero (Nat.zero_le _) rfl fit z).use t.enter
  refine ⟨_,?_,h⟩
  rw [Nat.sub_zero] at r
  rw [run,actual_eq,Code.evaluate,Code.eval,Code.invoke_add,r]
  rfl

theorem vector_scalar (fit : t.limit ≤ 2^63) :
    (t.run.map value) = (tail t.n t.m t.a t.b).map value := by
  obtain ⟨x,hx,ex⟩ := t.run_value fit
  obtain ⟨y,hy,ey⟩ := tail_run t.n t.m t.a t.b fit
  rw [hx,hy,Option.map_some,Option.map_some,ex,ey]
  rfl

end Task

end Tile

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

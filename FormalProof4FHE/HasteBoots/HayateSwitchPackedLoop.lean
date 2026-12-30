module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedLoads

@[expose] public section
/-! A tile represents eight independent sums. At the loop boundary
their sum is the dot product of precisely the processed rows, so the
fold across lanes can be postponed to the end of the tile. -/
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

theorem eight {F : Type} [AddCommMonoid F] (f : ℕ → F) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) + (∑ i : Lane, f (k+i.val)) =
      ∑ i ∈ Finset.range (k+8), f i := by
  rw [Finset.sum_range_add,Fin.sum_univ_eq_sum_range (fun i => f (k+i)) 8]

namespace Task
variable (t : Task) (start last : ℕ) (x : Sextic)

def join (y : Sextic) : Entry Reg Unit :=
  ⟨39,(50,row y)::(24,.word last)::(15,row x)::t.common,()⟩

attribute [local irreducible] applyFinish

theorem finish (s : Buffer) :
    Path vm body (t.inner last last x s) 2 (t.join last x (Output.result s)) := by
  intro b
  let e := t.inner last last x s
  let m := e.before vm body b 0
  have h : vm.run body (e.start b) 1 =
      .atBlock (if decide (last < last) then 32 else 33) m := rfl
  rw [decide_eq_false (lt_irrefl last)] at h
  rw [show 2 = 1+1 from rfl,Machine.run_add,h]
  let w := (Entry.mk 33 [] ()).before vm body m.slots 0
  change Entry.has _ (Code.resume 50 39 ((applyFinish fast (pack s)).map (·,w)))
  rw [apply_finish]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem oneGroup (i : ℕ) :
    t.upto i + ∑ k : Lane, value (lane (columns t.a i) k) * value (lane (columns t.b i) k) =
      t.upto (i+8) := eight t.atIndex i

theorem initial (s : Buffer) :
    Path vm body (t.inner last start x s) 0 (t.inner last start x s) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] Machine.run

theorem loop (d : ℕ) (le : start+d*8 ≤ last) (cap : d ≤ 2^20)
    (bound : last ≤ t.limit) (fit : t.limit ≤ 2^63) :
    ∃ s v, Path vm body (t.inner last start x empty) (d*9)
      (t.inner last (start+d*8) x s) ∧
      Represents s d v ∧ t.upto start + (∑ i, v i) = t.upto (start+d*8) := by
  induction d with
  | zero =>
    refine ⟨empty,fun _ => 0,t.initial start last x empty,empty_ok,?_⟩
    simp
  | succ d ih =>
    obtain ⟨s,v,run,ok,hv⟩ := ih (by omega) (by omega)
    have op := ok.next (by omega) (columns t.a (start+d*8)) (columns t.b (start+d*8))
    rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc]
    refine ⟨_,_,run.trans (t.step last (start+d*8) x s (by omega) bound fit),op,?_⟩
    rw [Finset.sum_add_distrib,← add_assoc,hv,t.oneGroup]

theorem part (d : ℕ) (lend : start+d*8 = last) (cap : d ≤ 2^20)
    (bound : last ≤ t.limit) (fit : t.limit ≤ 2^63) :
    ∃ y, Path vm body (t.inner last start x empty) (d*9+2) (t.join last x y) ∧
      t.upto start + value y = t.upto last := by
  obtain ⟨s,v,run,ok,hv⟩ := t.loop start last x d lend.le cap bound fit
  rw [lend] at run hv
  exact ⟨_,run.trans (t.finish last x s),by rw [Output.result_value ok cap,hv]⟩

end Task

end Tile

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

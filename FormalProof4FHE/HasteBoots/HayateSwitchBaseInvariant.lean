module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseStep

@[expose] public section
/-! The sum of both chains is the exact prefix of integer products.
Bounding the combined prefix bounds each individual addition, even
though scalar leftovers all use the first chain. -/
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

namespace BaseDot
open Source.Code (Entry Path Total)

def Exact (s : Chains) (n : ℕ) : Prop :=
  ∃ l r, HayateGoldSix.Lazy.Holds s.1 l ∧ HayateGoldSix.Lazy.Holds s.2 r ∧ l+r = n

theorem empty_exact : Exact ((0,0),(0,0)) 0 :=
  ⟨0,0,zero,zero,rfl⟩

namespace Exact
variable {s : Chains} {n : ℕ}

theorem left (ok : Exact s n) (a x : GoldWord) (bound : n+a.val*x.val < 2^159) :
    Exact (push s.1 a x,s.2) (n+a.val*x.val) := by
  obtain ⟨l,r,hl,hr,rfl⟩ := ok
  exact ⟨_,_,hl.plus (prod_lt a x) (by omega),hr,by omega⟩

theorem right (ok : Exact s n) (a x : GoldWord) (bound : n+a.val*x.val < 2^159) :
    Exact (s.1,push s.2 a x) (n+a.val*x.val) := by
  obtain ⟨l,r,hl,hr,rfl⟩ := ok
  exact ⟨_,_,hl,hr.plus (prod_lt a x) (by omega),by omega⟩

theorem finish (ok : Exact s n) (bound : n < 2^159) :
    goldValue (output s) = (n : Goldilocks) := by
  obtain ⟨l,r,hl,hr,rfl⟩ := ok
  exact (hl.merge hr (by omega)).finish bound

end Exact

namespace Task
variable (t : Task) (i : ℕ) (d : Fin 6)

def prefixSum := ∑ j ∈ Finset.range i, (t.a j d).val*(t.x j).val

theorem sum_lt (small : i < 2^30) : t.prefixSum i d < 2^159 := by
  calc
    _ ≤ ∑ _ ∈ Finset.range i, (2:ℕ)^128 :=
      Finset.sum_le_sum (fun j _ => (prod_lt (t.a j d) (t.x j)).le)
    _ = i * 2^128 := by simp
    _ < 2^159 := by omega

theorem advance_exact (s : Chains) (ok : Exact s (t.prefixSum i d)) (lt : i < t.len)
    (fit : t.len < 2^30) : Exact (t.advance i d s) (t.prefixSum (i+t.stride i) d) := by
  have h1 : t.prefixSum i d + (t.a i d).val*(t.x i).val < 2^159 := by
    simpa only [prefixSum,Finset.sum_range_succ] using t.sum_lt (i+1) d (by omega)
  have first := ok.left _ _ h1
  simp only [advance,stride]
  split
  · rename_i h
    have plenty : i+4 ≤ t.len := of_decide_eq_true h
    have endBound := t.sum_lt (i+4) d (by omega)
    simp only [prefixSum,Finset.sum_range_succ] at endBound ⊢
    unfold prefixSum at first
    have second := first.right (t.a (i+1) d) (t.x (i+1)) (by omega)
    have third := second.left (t.a (i+2) d) (t.x (i+2)) (by omega)
    exact third.right _ _ endBound
  · rw [prefixSum,Finset.sum_range_succ]
    exact first

end Task

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

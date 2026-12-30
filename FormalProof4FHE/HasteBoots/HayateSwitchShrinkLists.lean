module
public import FormalProof4FHE.HasteBoots.HayateSwitchShrinkInput

@[expose] public section
/-! The concrete tensor drain contracts the high bits. The geometric loop multiplies by the same factors as Power.shrink. -/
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

namespace Shrink
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Expansion (extend)
variable {p q : Plan K}
variable (r : Residual Goldilocks p) (γ : Fin q.d → K) (own : Bool)

theorem drained_eq {m d : ℕ} (len : n = m+d) (u : Tensor n K) (z : Fin d → K) :
    let t := storeTerm u
    let f := fun j => t.get (m+j)
    readTerm m {t with scale := t.scale * ∏ i ∈ range d,
      (f i false + extend z i * (f i true - f i false)), len := m} = u.restrict len z := by
  subst n
  dsimp only [readTerm,Tensor.restrict,Tensor.shrink,contract]
  congr 1
  · congr 1
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [storeTerm,extend,dite_eq_left i.isLt,dite_eq_left (Nat.add_lt_add_left i.isLt m)]
    rfl
  · funext i
    simp only [storeTerm,dite_eq_left (show i.val < m+d by omega)]
    rfl

theorem terms_eq (len : p.m = q.m+q.d) :
    let w := work q r γ own
    List.ofFn (fun i : Fin w.outputHeap.terms => readTerm q.m (w.outputHeap.tensor i)) =
      r.terms.map (fun u => u.restrict len γ) := by
  let w := work q r γ own
  refine mapped r.terms _ _ fun i => ?_
  change readTerm q.m (if i.val < r.terms.length then w.reduced i q.d else w.t i) = _
  rw [ite_eq_left i.isLt]
  have t : w.t i = storeTerm r.terms[i.val] := by
    change storeTerm (termOf r i) = _
    rw [termOf,List.getElem?_eq_getElem i.isLt]
    rfl
  rw [Work.reduced]
  simp only [Work.linear,Work.factor,t]
  exact drained_eq len _ γ

theorem powers_eq :
    let w := work q r γ own
    List.ofFn (fun i : Fin w.outputHeap.powers => readPower w.updated w.outputHeap i) =
      r.powers.map (fun u => u.shrink q.k γ) := by
  let w := work q r γ own
  refine mapped r.powers _ _ fun i => ?_
  change Power.mk (xAt w.updated i)
    (if i.val < r.powers.length then w.scaled i q.d else w.heap.scale i) = _
  rw [ite_eq_left i.isLt,x_eq]
  rw [Work.scaled,← Fin.prod_univ_eq_prod_range,Power.shrink]
  simp only [Work.multiplier,Work.y,w,work,memory,powerOf,List.getElem?_eq_getElem i.isLt,
    Option.getD_some]
  congr 2
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [extend,dite_eq_left l.isLt]

end Shrink

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

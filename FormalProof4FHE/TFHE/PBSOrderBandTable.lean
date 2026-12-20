module
public import FormalProof4FHE.TFHE.PBSOrderBandTest
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OrderBand
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open TwoWeights (tuned)
open LevelSix (fee rational)
variable {n d : ℕ}
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
variable (cs : Fin n → Cipher) (q : Tuple n)

def orders (q : Tuple n) (d : ℕ) :=
  (Finset.range d).filter fun i => 10 ≤ (OrderMix.slice (List.ofFn q).tail i).length

theorem scarce (h : remains cs) (hd : 7 ≤ d) (hi : d ≤ 16)
    (hr : q ∈ LevelSix.finer cs) (hg : Quarter.grid d q)
    {g r : ℕ} (hn : n ≤ g) (hp : 0 < r) (ht : fitsCount g d (g-5268) r) :
    (orders q d).card < r := by
  by_contra! he
  have hm : Greedy.gaps cs ≤ g-5268 := by
    have hx := h.2.1
    rw [ParityWalk.lost,Greedy.short] at hx
    unfold Greedy.gaps
    omega
  apply test cs q h hd hi hr hg (orders q d) (Finset.card_pos.mp (hp.trans_le he))
    (fun i hi => (Finset.mem_filter.mp hi).2)
  exact decide_eq_true ((increase hd hn hm).trans
    ((of_decide_eq_true ht).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ he))))

def limit (d : ℕ) :=
  match d with
  | 7 | 8 | 9 | 10 | 11 => 5517
  | 12 => 5502
  | 13 => 5466
  | 14 => 5436
  | 15 => 5411
  | _ => 5388

theorem frontier : ∀ i : Fin 10, fitsCount (limit (7+i.val)) (7+i.val)
    (limit (7+i.val)-5268) (7+i.val) := by decide +kernel

theorem all (h : remains cs) (hd : 7 ≤ d) (hi : d ≤ 16)
    (hr : q ∈ LevelSix.finer cs) (hg : Quarter.grid d q) (hn : n ≤ limit d) :
    (orders q d).card < d := by
  apply scarce cs q h hd hi hr hg hn (by omega)
  have he := frontier ⟨d-7,by omega⟩
  simpa only [Nat.add_sub_of_le hd] using he

theorem seven (h : remains cs) (hr : q ∈ LevelSix.finer cs) (hg : Quarter.grid 7 q)
    (hn : n ≤ 5339) : (orders q 7).card < 5 :=
  scarce cs q h le_rfl (by decide) hr hg hn (by decide) (by decide +kernel)

theorem seven_long (h : remains cs) (hr : q ∈ LevelSix.finer cs) (hg : Quarter.grid 7 q)
    (hn : n ≤ 5517) : (orders q 7).card < 6 :=
  scarce cs q h le_rfl (by decide) hr hg hn (by decide) (by decide +kernel)

theorem eight (h : remains cs) (hr : q ∈ LevelSix.finer cs) (hg : Quarter.grid 8 q)
    (hn : n ≤ 5517) : (orders q 8).card < 7 :=
  scarce cs q h (by decide) (by decide) hr hg hn (by decide) (by decide +kernel)
end Circuit.OrderBand
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

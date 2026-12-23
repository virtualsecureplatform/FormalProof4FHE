module
public import FormalProof4FHE.TFHE.PBSPaddedRank
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Padded
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (high low live turn)
set_option exponentiation.threshold 4096
variable {g e a m : ℕ}

/-- With initial density level 108 + 11a, a budget of 2⁻ᵉ per edge,
and at most g edges, the m-th promotion would require too many edges. -/
def fits (g e a m : ℕ) : Bool :=
  decide (e ≤ 68+11*a ∧ e+11*m ≤ 889 ∧
    (m+1)*g + m*(2*e+11*a) + 17*m*m < m*1796)

/-- At least 1779 - g - 2e - 11a - 34i edges leave the unpromoted
graph upon the next promotion. Use an additive inequality over ℕ. -/
def room (g e a i : ℕ) (s : Finset Op) :=
  s.card ≤ g ∧ (live s i).card + i*1796 ≤ (i+1)*g + i*(2*e+11*a) + 17*i*i

theorem initial (s : Finset Op) (h : s.card ≤ g) : room g e a 0 s := by
  refine ⟨h,?_⟩
  simpa [Grouped.live] using h

theorem stay (s : Finset Op) (b i : ℕ) (h : room g e a i s) : room g e a i (low s b) := by
  have hl : low s b ⊆ s := Finset.filter_subset _ _
  exact ⟨(Finset.card_le_card hl).trans h.1,
    (Nat.add_le_add (Finset.card_le_card (Finset.filter_subset_filter _ hl)) le_rfl).trans h.2⟩

theorem proceed (s : Finset Op) (b i : ℕ) (h : room g e a i s)
    (hd : 1778 < s.card + (high s b).card + 33*i + 2*e + 11*a) :
    room g e a (i+1) (s.image (turn b)) := by
  refine ⟨Finset.card_image_le.trans h.1,?_⟩
  have hl := Grouped.leaving s b i
  obtain ⟨hs,hr⟩ := h
  linarith only [hs,hr,hl,hd]

theorem stop (s : Finset Op) (h : fits g e a m) (hs : room g e a m s) : False := by
  have hh := (of_decide_eq_true h).2.2
  exact hh.not_ge ((Nat.le_add_left _ _).trans hs.2)

def allowance (e i d : ℕ) : ℝ := d * (1 / 2^(e+11*i))

theorem move_price (i d : ℕ) :
    2048 * allowance e (i+1) d = allowance e i d := by
  unfold allowance
  rw [show e+11*(i+1) = e+11*i+11 by omega,pow_add]
  ring

theorem payment (d i : ℕ) (hd : 1 ≤ d) (h : fits g e a m) (hi : i ≤ m) :
    d*(2^39/2^Slope.level (a+i)) + 2^(889-(e+11*i))/2^890 ≤ allowance e i d := by
  obtain ⟨ha,hb,_⟩ := of_decide_eq_true h
  have hh : (2:ℝ)^39 / 2^Slope.level (a+i) ≤ 1/2^(e+11*i+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),←pow_add,one_mul]
    apply pow_le_pow_right₀ (by norm_num)
    unfold Slope.level
    omega
  have he : (2:ℝ)^(889-(e+11*i))/2^890 = 1/2^(e+11*i+1) := by
    rw [div_eq_div_iff (by positivity) (by positivity),←pow_add,one_mul,
      show 889-(e+11*i)+(e+11*i+1) = 890 by omega]
  refine (add_le_add (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)) he.le).trans ?_
  rw [allowance,pow_succ]
  have hn : (1:ℝ) ≤ d := by exact_mod_cast hd
  field_simp
  linarith only [hn]
end Circuit.Padded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

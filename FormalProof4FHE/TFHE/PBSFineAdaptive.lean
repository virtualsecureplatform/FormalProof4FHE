module
public import FormalProof4FHE.TFHE.PBSFineCheck
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Fine
open Triple.Dormant Energy

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (W : SwitchMasks)
local notation "S" => withRing s R

def possible (v : Vector) : Prop :=
  ∃ j, heavy (reference s v j (keyErrors r) t) R

theorem same {u v : Vector} (h : Stride.Same u v) :
    flag (possible s t R r u) = flag (possible s t R r v) := by
  apply congrArg flag
  apply propext
  apply exists_congr
  intro j
  obtain ⟨_,_,hd,_⟩ := Stride.trace_same s t r R j h
  simp only [heavy,hd]

theorem realize {v : Vector} {p : Trial} (hp : Represents s t r v p) (h : heavy p R) :
    possible s t R r v := by
  let j := cell p
  let q := reference s v j (keyErrors r) t
  have hq := ref_repr s t r v j
  have hc : cell p = cell q := (pilot_cell s v j (keyErrors r) t rfl).symm
  have ha := hp.mask.trans hq.mask.symm
  have hk := hp.key.trans hq.key.symm
  have hs (i old u) : p.step i old u = q.step i old u :=
    (hp.step i old u).trans ((advance_eq s t r p.addr q.addr ha hk i old u).trans
      (hq.step i old u).symm)
  have hd := (congr_trace p q R (hp.lut.trans hq.lut.symm) hc ha hk
    (hp.high.trans hq.high.symm) hs).2
  refine ⟨j,?_⟩
  change heavy q R
  simpa only [heavy,hd] using h

def event : Prop :=
  Stride.Shiftable (record S t r a b W) ∧ heavy (current s t r a b R W) R

theorem transfer :
    (𝔼 W, flag (event s t R r a b W)) ≤ 𝔼 v, flag (possible s t R r v) := by
  refine le_trans ?_ (Stride.dominate S t r a b
    (fun v => flag (possible s t R r v)) (fun _ => flag_nonneg _) (fun _ _ h => same s t R r h))
  apply Finset.expect_le_expect
  intro V _
  by_cases hf : Stride.Shiftable (record S t r a b V)
  · rw [flag_true hf,one_mul]
    exact monoFlag fun h => realize s t R r (realized s t r a b R V) h.2
  rw [flag_false hf,zero_mul,flag_false (fun h => hf h.1)]

theorem possible_bound (ha : ActiveKey s) (v : Vector) :
    (𝔼 R, flag (possible s t R r v)) ≤ 1/2^62 := by
  have hh (j) := heavy_bound (reference s v j (keyErrors r) t) (show ActiveKey _ from ha)
  refine (Circuit.Four.sum_bound (fun (j : Fin 2048) R =>
    heavy (reference s v j (keyErrors r) t) R) hh).trans ?_
  norm_num

/-- Includes every address, with any fixed row errors and any two
input trees. No conditioning on success of an earlier gate is used. -/
theorem adaptive (ha : ActiveKey s) :
    (𝔼 R, 𝔼 W, flag (event s t R r a b W)) ≤ 1/2^62 := by
  refine (Finset.expect_le_expect fun R _ => transfer s t R r a b).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun v _ => possible_bound s t r ha v

end Fine
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

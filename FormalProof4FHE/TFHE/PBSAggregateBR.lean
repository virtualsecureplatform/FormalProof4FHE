module
public import FormalProof4FHE.TFHE.PBSAggregatePilot
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Aggregate
open Triple.Dormant Energy

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (i j : Bool)
local notation "S" => withRing s R

variable (q : ℚ)

def rotationBody (W : SwitchMasks) :=
  let p := current s t r a b R W
  Near i j p.addr.index ∧ ¬ heavy p R ∧
    ∀ x : Tape stock, x none = 0 → raw x = r → 1/8 - (q:ℝ) ≤ |brValue p R x|

def rotation (W : SwitchMasks) :=
  Free (record S t r a b W) ∧ rotationBody s t R r a b i j q W

def candidates (w : Vector) (x : RowWords) :=
  ∃ k, extreme q s t R w (offsets i j s w k) x

theorem rotation_transfer (W : SwitchMasks) (h : rotationBody s t R r a b i j q W) :
    candidates s t R i j q (observed S t r a b W) r := by
  obtain ⟨hn,hd,hb⟩ := h
  let m := observed S t r a b W
  let p := current s t r a b R W
  have hp := realized s t r a b R W
  obtain ⟨k,ha⟩ := near_cell s t r i j hp hn
  refine ⟨k,?_⟩
  let c := offsets i j s m k
  have hc : cell p = cell (reference s m c (keyErrors r) t) :=
    ha.trans (pilot_cell s m c (keyErrors r) t rfl).symm
  have eq := same_path s t r hp (ref_repr s t r m c) hc R
  refine ⟨?_,fun x hx hr => ?_⟩
  · intro hh
    exact hd ((issue_eq s t R 0 r hp (ref_repr s t r m c) hc).2.mpr hh)
  exact (hb x hx hr).trans (congrArg abs (eq x).1).le

variable (rows : RowLaws stock)

set_option maxHeartbeats 120000 in
theorem br_bound {bits : ℕ} (ok : fits bits q proxy = true) :
    (dist rows).real {w | rotation s t R w.2 a b i j q w.1} ≤ 511*(1/2^(bits+1)) := by
  let g := fun w : Vector × RowWords => candidates s t R i j q w.1 w.2
  refine (compare_draw (rowDist rows) (fun w : Point => rotation s t R w.2 a b i j q w.1) g ?_).trans ?_
  · intro x
    refine le_trans ?_ (dominate S t x a b (fun v => flag (g (v,x))) (fun _ => flag_nonneg _))
    apply Finset.expect_le_expect
    intro W _
    by_cases h : rotation s t R x a b i j q W
    · rw [flag_true h,flag_true h.1,one_mul]
      exact (flag_true (rotation_transfer s t R x a b i j q W h.2)).symm.le
    rw [flag_false h]
    exact mul_nonneg (flag_nonneg _) (flag_nonneg _)
  apply Gates.average _ _ (by positivity)
  intro v
  let A (k : Fin 511) := Set.ofPred (extreme q s t R v (offsets i j s v k))
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le A).trans
    ((Finset.sum_le_sum (fun k _ => fixed_tail rows q s t R v (offsets i j s v k) ok)).trans ?_))
  · intro x hx
    exact Set.mem_iUnion.mpr hx
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_rfl

end Aggregate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

module
public import FormalProof4FHE.TFHE.PBSHistoryKS
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (i j : Bool)
local notation "S" => withRing s R

def rotationBody (W : SwitchMasks) :=
  let p := current s t r a b R W
  Near i j p.addr.index ∧ capOK p R ∧
    ∀ x : Tape stock, x none = 0 → raw x = r → 1/8 - (reserve:ℝ) ≤ |brValue p R x|

def rotation (W : SwitchMasks) :=
  Free (record S t r a b W) ∧ rotationBody s t R r a b i j W

theorem rotation_transfer (W : SwitchMasks) (h : rotationBody s t R r a b i j W) :
    candidates t (offsets i j) s R (observed S t r a b W) r := by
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
  refine ⟨(eq 0).2.mp hd,fun x hx hr => ?_⟩
  exact (hb x hx hr).trans (congrArg abs (eq x).1).le

variable (rows : RowLaws stock)

set_option maxHeartbeats 120000 in
theorem br_bound :
    (dist rows).real {w | rotation s t R w.2 a b i j w.1} ≤ 511/2^52 := by
  let g := fun w : Vector × RowWords => candidates t (offsets i j) s R w.1 w.2
  refine (compare_draw (rowDist rows) (fun w : Point => rotation s t R w.2 a b i j w.1) g ?_).trans ?_
  · intro x
    refine le_trans ?_ (dominate S t x a b (fun v => flag (g (v,x))) (fun _ => flag_nonneg _))
    apply Finset.expect_le_expect
    intro W _
    by_cases h : rotation s t R x a b i j W
    · rw [flag_true h,flag_true h.1,one_mul]
      exact (flag_true (rotation_transfer s t R x a b i j W h.2)).symm.le
    rw [flag_false h]
    exact mul_nonneg (flag_nonneg _) (flag_nonneg _)
  apply Gates.average _ _ (by norm_num)
  intro v
  have : IsProbabilityMeasure (pairNoise rows) := by unfold pairNoise; infer_instance
  have he : HasLaw Prod.fst (rowDist rows) (noises rows) := measurePreserving_fst.hasLaw
  have hc := candidates_bound rows t (offsets i j) s R v
  rw [he.measureReal_eq (p := candidates t (offsets i j) s R v)
    ((Set.to_countable _).measurableSet)] at hc
  exact hc.trans (by norm_num)
variable (reuse : Bool)
local notation "B" => second reuse a b

def tails (W : SwitchMasks) :=
  rotation s t R r a B i j W ∨
    tailEvent s t R r a b reuse margin W ∨ jointEvent s t R r a b reuse W

theorem tails_bound :
    (dist rows).real {w | tails s t R w.2 a b i j reuse w.1} ≤ 1182/2^53 := by
  refine (measureReal_union_le _ _).trans ((add_le_add (br_bound s t R a B i j rows)
    ((measureReal_union_le _ _).trans (add_le_add (ks_bound s t R a b reuse rows margin_ok)
      (moderate s t R a b reuse rows)))).trans ?_)
  norm_num
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

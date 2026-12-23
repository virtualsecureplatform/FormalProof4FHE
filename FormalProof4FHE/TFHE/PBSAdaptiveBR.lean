module
public import FormalProof4FHE.TFHE.PBSAdaptiveWindow
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
variable (t : Twiddles) (reuse i j k l : Bool) (v : Sample)

def path3 :=
  now (setup v.1.1) t v.2.1 (branch v.1.1 v.2 false i j)
    (branch v.1.1 v.2 true k l) reuse v.1.2.1 v.1.2.2

def window3 :=
  Near (Gate.nand.truth i j) (bit reuse i j k l) (path3 t reuse i j k l v).addr.index

def brLarge :=
  ∀ x : Tape stock, x none = 0 → raw x = v.2.1 →
    1/8 - (reserve:ℝ) ≤ |brValue (path3 t reuse i j k l v) v.1.2.1 x|

/-- The large-row event on the actual adaptive path. No independence
between either operand and the row words is required. -/
def brEvent :=
  enabled t reuse i j k l v ∧ window3 t reuse i j k l v ∧
    capOK (path3 t reuse i j k l v) v.1.2.1 ∧ brLarge t reuse i j k l v

theorem transfer (h : brEvent t reuse i j k l v) :
    costly t reuse i j k l (offsets (Gate.nand.truth i j) (bit reuse i j k l)) v := by
  obtain ⟨he,hn,hd,hb⟩ := h
  let s := setup v.1.1
  let m := picked t reuse i j k l v
  let p := path3 t reuse i j k l v
  have hp : Represents s t v.2.1 m p :=
    represents s t v.2.1 (branch v.1.1 v.2 false i j) (branch v.1.1 v.2 true k l) reuse v.1.2.1 v.1.2.2
  obtain ⟨a,ha⟩ := near_cell s t v.2.1 (Gate.nand.truth i j) (bit reuse i j k l) hp hn
  refine ⟨he,a,?_⟩
  let c := offsets (Gate.nand.truth i j) (bit reuse i j k l) s m a
  have hc : cell p = cell (reference s m c (keyErrors v.2.1) t) :=
    ha.trans (pilot_cell s m c (keyErrors v.2.1) t rfl).symm
  have eq := same_path s t v.2.1 hp (ref_repr s t v.2.1 m c) hc v.1.2.1
  refine ⟨(eq 0).2.mp hd,fun x hx hr => ?_⟩
  exact (hb x hx hr).trans (congrArg abs (eq x).1).le

theorem br_bound (rows : RowLaws stock) :
    (law rows).real (Set.ofPred (brEvent t reuse i j k l)) ≤ 511/2^52 := by
  refine (measureReal_mono ?_).trans ((adaptive_bound rows t reuse i j k l
    (offsets (Gate.nand.truth i j) (bit reuse i j k l))).trans (by norm_num))
  exact fun w h => transfer t reuse i j k l w h

end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct

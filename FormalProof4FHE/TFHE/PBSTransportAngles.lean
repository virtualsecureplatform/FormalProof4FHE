module
public import FormalProof4FHE.TFHE.PBSTransportCompare
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Transport
open Triple.Dormant
abbrev Angles := RoundIdx → Fin 2049
abbrev Observation := Secret × RingTape × RowWords × Angles

/-- There is a separate bin for the carry to 2048. -/
def angles (v : Vector) : Angles := fun i =>
  ⟨((v i).val+16)/32,by have h := (v i).isLt; change (v i).val < 65536 at h;omega⟩

theorem same {u v : Vector} (h : angles u = angles v) : Stride.Same u v := by
  intro i
  have hi := congrArg Fin.val (congrFun h i)
  norm_num [angles] at hi
  norm_num [nearest,halfStep]
  omega

variable {n : ℕ}

/-- No earlier angles, switch mask table or original primary ciphertexts
are included in this observation. -/
def observe (w : Batch n) (u : Vector) : Observation :=
  (w.1,w.2.2.1,w.2.2.2.2,angles u)

def adverse (t : Twiddles) (i j : Bool) (d : ℕ) (w : Batch n) (u : Vector) :=
  ¬exceptional w.1 ∧ Coupled.possible (secret w.1) t w.2.2.1 w.2.2.2.2 i j u d

theorem observe_eq (t : Twiddles) (i j : Bool) (d : ℕ) (x y : Batch n) (u v : Vector)
    (h : observe x u = observe y v) (hx : adverse t i j d x u) :
    adverse t i j d y v := by
  simp only [observe,Prod.mk.injEq] at h
  unfold adverse at *
  rw [← h.1,← h.2.1,← h.2.2.1]
  refine ⟨hx.1,?_⟩
  have he := FourStep.same (secret x.1) t x.2.2.1 x.2.2.2.2 i j d (same h.2.2.2)
  by_contra hn
  rw [flag_true hx.2,flag_false hn] at he
  norm_num at he

end Circuit.Transport
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

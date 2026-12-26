module
public import FormalProof4FHE.TFHE.PBSSeamZero
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Seam
open Double Triple.Dormant
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (R : RingTape)

def bins (u : Vector) : Merge.Off := fun i =>
  ⟨((u i).val+16)/32 % 2048, Nat.mod_lt _ (by decide)⟩

theorem reduced {u v : Vector} (h : bins u = bins v) (i : RoundIdx) :
    nearest (u i).val 5 = nearest (v i).val 5 ∨
      nearest (u i).val 5 % 2048 = 0 ∧ nearest (v i).val 5 % 2048 = 0 := by
  have he := congrArg Fin.val (congrFun h i)
  have hu := (u i).isLt
  have hv := (v i).isLt
  norm_num [nearest,halfStep,bins] at *
  omega

theorem state {u v : Vector} (j : Fin 2048) (h : bins u = bins v)
    (k : ℕ) (hle : k ≤ stock.n) :
    (refTrial s t r u j).state R k = (refTrial s t r v j).state R k := by
  let p := refTrial s t r u j
  let q := refTrial s t r v j
  have hp := ref_repr s t r u j
  have hq := ref_repr s t r v j
  have hc : cell p = cell q := (pilot_cell s u j _ t rfl).trans (pilot_cell s v j _ t rfl).symm
  have hk : p.addr.key = q.addr.key := hp.key.trans hq.key.symm
  induction k with
  | zero => rw [Trial.state_zero,Trial.state_zero]; exact start_eq p q (hp.lut.trans hq.lut.symm) hc
  | succ k ih =>
    let i : RoundIdx := ⟨k,hle⟩
    refine (p.state_step R i).trans (Eq.trans ?_ (q.state_step R i).symm)
    have hi : p.state R i.val = q.state R i.val := ih (by omega)
    rw [hi]
    refine (hp.step i _ _).trans ((step s t r p.addr q.addr hk i _ _ ?_).trans (hq.step i _ _).symm)
    change (angle (reference s u j (keyErrors r) t).addr i =
      angle (reference s v j (keyErrors r) t).addr i ∨ _)
    simp only [p,q,refTrial,angle,hp.mask,hq.mask]
    exact reduced h i

theorem output {u v : Vector} (j : Fin 2048) (h : bins u = bins v) :
    Layer.output s t r u j R = Layer.output s t r v j R :=
  congrArg extractCipher (state s t r R j h stock.n le_rfl)
end Circuit.Seam
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

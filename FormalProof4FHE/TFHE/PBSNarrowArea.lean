module
public import FormalProof4FHE.TFHE.PBSNarrowScatter
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Narrow
open Double Triple.Dormant Fiber Smooth
open Rectangle (alternating pair rect Code Choice reconstruct)
set_option exponentiation.threshold 60000

open DoubleView (lifted)

def trialAt (x z y w : Space) := lifted (rect x z) (y-x) (w-x)
def area (x z : Space) := 𝔼 y, 𝔼 w, flag (trialAt x z y w)

theorem shift (x z : Space) :
    (𝔼 u, 𝔼 v, flag (lifted (rect x z) u v)) = area x z := by
  symm
  refine Fintype.expect_equiv (Equiv.addRight (-x)) _ _ fun u => ?_
  refine Fintype.expect_equiv (Equiv.addRight (-x)) _ _ fun v => ?_
  simp only [trialAt,sub_eq_add_neg,Equiv.coe_addRight]

def Fine {α : Type} [Fintype α] (F : RingTape → α → Space) :=
  (𝔼 R, 𝔼 a, 𝔼 b, area (F R a) (F R b)) ≤ 1/2^2721

theorem primary_at (x u v : Space) : (𝔼 z, flag (trialAt x z u v)) ≤ bill u v := by
  have he : (𝔼 z, flag (trialAt x z u v)) = 𝔼 z, flag (trialAt x (x+z) u v) :=
    (Fintype.expect_equiv (Equiv.addLeft x) _ (fun z => flag (trialAt x z u v)) fun _ => rfl).symm
  rw [he]
  refine Finset.expect_le_expect fun z _ => monoFlag ?_
  rintro ⟨y,y',d,e,h,hb,hc⟩
  have hu : u = x + (y+widen d) := by rw [hb];abel
  have hv : v = x + (y'+widen e) := by rw [hc];abel
  rw [hu,hv]
  apply cover _ _ _ _ _ d e h
  intro i
  have ht := plus x z i
  refine ⟨0,by decide,?_⟩
  unfold Int.ModEq at ht ⊢
  omega

theorem primary : Fine (fun _ => (id : Space → Space)) := by
  refine Finset.expect_le Finset.univ_nonempty fun _ _ =>
    Finset.expect_le Finset.univ_nonempty fun x _ => ?_
  change (𝔼 z, area x z) ≤ _
  unfold area
  rw [Exposure.reorder]
  have hb : (𝔼 u, 𝔼 v, bill u v) ≤ 1/2^2721 := uniform.trans (by norm_num)
  exact le_trans (Finset.expect_le_expect fun _ _ =>
    Finset.expect_le_expect fun _ _ => primary_at _ _ _) hb

end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

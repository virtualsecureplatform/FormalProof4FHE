module
public import FormalProof4FHE.TFHE.PBSRouteTest
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Route
open Double Triple.Dormant Fiber Slide Coupled

set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
variable {d c : ℕ}

abbrev Score := List Op → Op → ℕ

/-- A score bounds an ordinary-secret local miss under the original
joint draw. The number 4096 denotes an unavailable estimate. -/
def Sound (n d c : ℕ) (f : Score) :=
  ∀ (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
    (os : List Op) (o : Op), f os o < 4096 →
    (stockLaw rows (n+1)).real {v | ¬ exceptional v.1 ∧ fault d bits t os o v} ≤
      ((f os o:ℝ) + c)/2^50

theorem sound_of_estimate (hr : Rate d c) : Sound n d c (estimate n) := by
  intro b r t os o h
  have hb := (measureReal_union_le _ _).trans
    (add_le_add (estimate_bound b r t os o h) (hr b r t os o))
  rw [add_div]
  refine (measureReal_mono ?_).trans hb
  intro v hv
  exact or_iff_not_imp_left.mpr fun hu => ⟨hv.1,hv.2,not_not.mp hu⟩

def best (f g : Score) : Score := fun os o => min (f os o) (g os o)

theorem best_sound {f g : Score} (hf : Sound n d c f) (hg : Sound n d c g) :
    Sound n d c (best f g) := by
  intro b r t os o h
  rw [best] at h ⊢
  rcases le_total (f os o) (g os o) with hl|hl
  · rw [min_eq_left hl] at h ⊢
    exact hf b r t os o h
  rw [min_eq_right hl] at h ⊢
  exact hg b r t os o h

def reduced (n : ℕ) (f : Score) : Score :=
  fun os o => f (Cone.code n os o) (Cone.root n os o)

theorem reduced_sound {f : Score} (hf : Sound n d c f) : Sound n d c (reduced n f) := by
  intro b r t os o h
  refine (measureReal_mono ?_).trans (hf b r t (Cone.code n os o) (Cone.root n os o) h)
  exact fun v hv => ⟨hv.1,(cone_eq d b t os o v).mpr hv.2⟩

def score (n : ℕ) : Score := best (estimate n) (reduced n (estimate n))

theorem score_sound (hr : Rate d c) : Sound n d c (score n) :=
  best_sound (sound_of_estimate hr) (reduced_sound (sound_of_estimate hr))

theorem includes (os : List Op) (o : Op) (h : Radius.fits n os o) :
    score n os o ≤ (Cone.schedule n os o).length := by
  have hl : (Cone.code n os o).length ≤ 846 := by
    have he := h.1
    rw [Cone.schedule,List.length_cons] at he
    omega
  refine (min_le_right _ _).trans ?_
  have hs : Slide.check n (Cone.root n os o :: Cone.code n os o) := h.2
  simp only [reduced,estimate,hl,hs,↓reduceIte,Cone.schedule,List.length_cons]
  exact min_le_left _ _

end Circuit.Route
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

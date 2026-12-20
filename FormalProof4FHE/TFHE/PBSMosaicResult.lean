module
public import FormalProof4FHE.TFHE.PBSMosaicTranslate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mosaic
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 20000
open Merge (representative Frame)
open Basin (Bins)
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (i j : Fin 2048)

theorem fits_neg {m : ℤ} {x : Stamp} (h : fits m x) : fits m (-x) := by
  refine ⟨by rw [Prod.fst_neg,h.1,neg_zero],fun i => ?_⟩
  obtain ⟨e,he,hh⟩ := h.2 i
  exact ⟨-e,by simpa only [abs_neg] using he,by rw [Prod.snd_neg,Pi.neg_apply,hh,Int.cast_neg]⟩

theorem sparse_neg {α : Type} [Fintype α] {f : α → RingTape → Stamp} (h : sparse f) :
    sparse (fun u R => -f u R) := by
  refine le_trans ?_ h
  refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ =>
    Finset.expect_le_expect fun R _ => monoFlag fun hn => ?_
  have := fits_neg hn
  rwa [neg_sub,neg_sub_neg] at this

/-- The masks may be shifted separately by arbitrary functions fixed before the
row tape. A further common target can depend on the entire row tape. -/
theorem offsets (a b : Bins → Vector) (target : RingTape → Stamp) :
    (𝔼 u, 𝔼 v, 𝔼 R, flag (fits 64 (stamp s t r i (representative u) R + put (a u) -
      (stamp s t r j (representative v) R + put (b v) + target R)))) ≤ 1/2^6928 :=
  translated _ _ (bins s t r i a) (bins s t r j b) target

theorem probes (a b : Vector → Vector) (target : RingTape → Stamp) :
    (𝔼 u, 𝔼 v, 𝔼 R, flag (fits 64 (stamp s t r i u R + put (a u) -
      (stamp s t r j v R + put (b v) + target R)))) ≤ 1/2^6928 :=
  translated _ _ (vectors s t r i a) (vectors s t r j b) target
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

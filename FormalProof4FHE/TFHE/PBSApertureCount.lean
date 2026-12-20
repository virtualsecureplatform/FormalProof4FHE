module
public import FormalProof4FHE.TFHE.PBSApertureCell
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Aperture
open Triple.Dormant Response
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (k : Response.Fixed) (c : Cipher)

theorem interval (h : active c) {u v : Vector} (he : target k c u = target k c v) :
    Polar.rank (withRing (secret k.1) k.2.1) u ≤ Polar.rank (withRing (secret k.1) k.2.1) v + 64 := by
  have hw := bound (withRing (secret k.1) k.2.1) (keyErrors k.2.2) c (conditioned k c u 0) (conditioned k c v 0) he
  unfold conditioned at hw
  rw [realizes _ _ _ h,realizes _ _ _ h] at hw
  exact hw

theorem point (h : active c) (y : Frame) :
    (𝔼 u, flag (target k c u = y)) ≤ 311 / Fintype.card Frame := by
  refine le_trans ?_ (Polar.ratio Fintype.card_pos Fintype.card_pos (Polar.scaling _ Peak.numeric))
  refine Polar.subset _ (Polar.code (withRing (secret k.1) k.2.1)) Peak.total Peak.interval ?_
    (fun _ _ hu hv => interval k c h (hu.trans hv.symm))
  intro u v hu hv
  exact Polar.recover (withRing (secret k.1) k.2.1) ((target_angles k c h u).symm.trans
    ((congrArg Prod.snd (hu.trans hv.symm)).trans (target_angles k c h v)))

theorem atom (h : active c) (y : Frame) :
    (𝔼 W, flag (Merge.frame t (attach k W) c = y)) ≤ 311 / Fintype.card Frame := by
  rw [Response.integrate t k c h (fun z _ => flag (z = y))]
  simp only [Fintype.expect_const]
  exact point k c h y
end Circuit.Aperture
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

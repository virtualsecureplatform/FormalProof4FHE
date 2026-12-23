module
public import FormalProof4FHE.TFHE.PBSHybridMargin
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows

variable (os : List Op) (o : Op)
variable (z y : Frame)
variable (m : Inputs (n+1))
local notation "v" => logic (source bits) os

def danger (a : Merge.Key) := event t d bits os o z y a m ∧ active (ask t bits os o z y a m)

theorem detect {u : ℕ} (h : Room d u) (ho : ¬computed os o)
    (a : Merge.Key) (he : danger t d bits os o z y m a) (hg : Mixed.light a) :
    raised t bits os o z y m u a ∨ rotated t d bits os o z y m (v o.1) (v o.2) a := by
  have ha := he.2
  have ⟨hk,_,hl,hr,hf⟩ := he.1.resolve_left (not_not.mpr ha)
  let s := secret a.1
  let R := a.2.1
  let W := a.2.2.1
  let r := a.2.2.2
  let S := withRing s R
  let x := ask t bits os o z y a m
  let b := Tree.leaf (picked t bits os o.1 z a m)
  let c := Tree.leaf (picked t bits os o.2 (second o z y) a m)
  by_cases hw : inWindow s t R r b c (v o.1) (v o.2) W
  · have hm : Aggregate.misses s t R r b c (v o.1) (v o.2) W d := by
      refine ⟨Radius.shrink (by decide : 0 < 42) (required_min d os h.low _) hl,
        Radius.shrink (by decide : 0 < 42) (required_min d os h.low _) hr,fun hx => hf ?_⟩
      rw [← Merge.reconstruct]
      rw [Direct.run,nand_eq] at hx
      exact hx
    exact Or.inr ⟨hk,Stride.of_free _ (available _ ha),hw,
      Spectral.rotate s t R r b c _ _ W d hm hg hw⟩
  left
  refine ⟨ha,?_⟩
  by_contra hn
  exact hw (Address.window (addr S (keyErrors r) x W) (Native.phase S x) _ _ _
    (mixed_margin hl hr (bound d os o h ho)) (Address.exact_terms S x W r) hn)
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

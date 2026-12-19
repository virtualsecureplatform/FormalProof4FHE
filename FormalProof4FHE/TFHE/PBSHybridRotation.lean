module
public import FormalProof4FHE.TFHE.PBSHybridAddress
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
variable (i j : Bool)

def rotated (a : Merge.Key) :=
  let l := Tree.leaf (picked t bits os o.1 z a m)
  let r := Tree.leaf (picked t bits os o.2 (second o z y) a m)
  ActiveKey (secret a.1) ∧ Spectral.event (secret a.1) t a.2.1 a.2.2.2 l r i j a.2.2.1 d

theorem selected (a : Secret) (R : RingTape) :
    (dist rows).real {p | rotated t d bits os o z y m i j (a,R,p)} ≤
      𝔼 u, (rowDist rows).real {r | Spectral.possible (secret a) t R r i j u d} := by
  rw [← Coupled.mean_left (rowDist rows) (fun u r => Spectral.possible (secret a) t R r i j u d)]
  refine compare_draw (rowDist rows) _ _ fun r => ?_
  let l := Tree.leaf (picked t bits os o.1 z (a,R,0,r) m)
  let b := Tree.leaf (picked t bits os o.2 (second o z y) (a,R,0,r) m)
  refine le_trans ?_ (Spectral.transfer (secret a) t R r l b i j d)
  exact Finset.expect_le_expect fun _ _ => monoFlag fun h => h.2

theorem rotation {c : ℝ} (L : Margin.Limit d c) :
    (μ).real (Set.ofPred (rotated t d bits os o z y m i j)) ≤ c := by
  rw [Merge.keys,Coupled.mean_left (History.law rows) (fun k u => rotated t d bits os o z y m i j (k,u))]
  refine le_trans ?_ L.mean
  refine Finset.expect_le_expect fun a _ => ?_
  by_cases h : ActiveKey (secret a)
  · rw [History.law,Coupled.mean_left (dist rows) (fun R p => rotated t d bits os o z y m i j (a,R,p))]
    refine (Finset.expect_le_expect fun R _ => selected t d bits rows os o z y m i j a R).trans ?_
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun u _ => Margin.possible L a t i j rows h u
  simp only [rotated,h,false_and,Set.ofPred_false,measureReal_empty]
  exact L.nonnegative a
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

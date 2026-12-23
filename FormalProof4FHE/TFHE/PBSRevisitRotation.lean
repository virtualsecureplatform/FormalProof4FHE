module
public import FormalProof4FHE.TFHE.PBSRevisitAddress
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Revisit
open Triple.Dormant
open Merge (Key Frame)
open Mirror (raised accepted selected)
open Address (LowFields)
variable (rows : RowLaws stock) (t : Twiddles) (z : Frame) (k : Secret)
    (n : ℕ) (i : Bool)
local notation "S" => secret k
local notation "A" => root t z k
set_option exponentiation.threshold 8192

variable {c : ℝ} (L : Margin.Limit 55 c)

theorem rotation (ha : ActiveKey S) :
    (law rows).real {p | Spectral.event S t p.1 p.2.2 (A p.1 p.2.2 (n+1))
      (A p.1 p.2.2 (n+1)) i i p.2.1 55} ≤ L.atKey k := by
  rw [law,Coupled.mean_left (dist rows) (fun R p => Spectral.event S t R p.2
    (A R p.2 (n+1)) (A R p.2 (n+1)) i i p.1 55)]
  have h (R) :
      (dist rows).real {p | Spectral.event S t R p.2 (A R p.2 (n+1))
        (A R p.2 (n+1)) i i p.1 55} ≤
      𝔼 v, (rowDist rows).real {r | Spectral.possible S t R r i i v 55} := by
    rw [← Coupled.mean_left (rowDist rows) (fun v r => Spectral.possible S t R r i i v 55)]
    exact compare_draw (rowDist rows)
      (fun p : Point => Spectral.event S t R p.2 (A R p.2 (n+1))
        (A R p.2 (n+1)) i i p.1 55)
      (fun p : Vector × RowWords => Spectral.possible S t R p.2 i i p.1 55)
      (fun r => Spectral.transfer S t R r (A R r (n+1)) (A R r (n+1)) i i 55)
  refine (Finset.expect_le_expect fun R _ => h R).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun v _ => Margin.possible L k t i i rows ha v

def charged (w : Sample) :=
  let b := A w.1 w.2.2 (n+1)
  ¬Spectral.heavy S w.1 ∧ accepted 55 S t b b i i true 55 w

theorem gate (ha : ActiveKey S) :
    (law rows).real (Set.ofPred (charged t z k n i)) ≤ Margin.atKey L k 45 := by
  have he := measureReal_union_le (μ := law rows)
    {w | raised k t w.1 w.2.2 (A w.1 w.2.2 (n+1)) (A w.1 w.2.2 (n+1)) true 55 w.2.1}
    {w | Spectral.event S t w.1 w.2.2 (A w.1 w.2.2 (n+1)) (A w.1 w.2.2 (n+1)) i i w.2.1 55}
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (he.trans (add_le_add
    (address rows t z k n) (rotation rows t z k n i L ha)))
  rintro w ⟨hg,hi,hj,hn,hf⟩
  let b := A w.1 w.2.2 (n+1)
  by_cases hw : inWindow S t w.1 w.2.2 b b i i w.2.1
  · exact Or.inr ⟨hf.1,hw,Spectral.rotate S t w.1 w.2.2 b b i i w.2.1 55
      ⟨Radius.shrink (by decide) (by decide : 42 ≤ 55) hi,
       Radius.shrink (by decide) (by decide : 42 ≤ 55) hj,hn⟩ hg hw⟩
  exact Or.inl (Mirror.exit k t _ _ b b true i i _ 55 hi hj hw hf)
end Circuit.Revisit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

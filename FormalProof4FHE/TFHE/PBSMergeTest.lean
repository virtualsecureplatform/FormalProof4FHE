module
public import FormalProof4FHE.TFHE.PBSMergeInitial
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
variable (rows : RowLaws stock) (t : Twiddles) (k : Secret) (R : RingTape)
  (ct : Cipher) (d : ℕ)
local notation "S" => withRing (secret k) R

/-- Fix the request after all ring data are known. The switch row
coordinates in r are not needed to compute this request. -/
def switched (v : Address.LowFields) (r : RowWords) :=
  ∀ x : Tape stock, x none = 0 → raw x = r → Address.large k R ct d v x

include t in
theorem needed (W : SwitchMasks) (v : Address.LowFields) (r u : RowWords)
    (h : Address.alert d (Address.signal S ct W (blend r u) v)) :
    switched k R ct d v u := by
  intro x hx hu
  have hr := restored r x
  rw [hu] at hr
  have hn := Address.needed t k R ct W (restore r x) d v hx (hr.symm ▸ h)
  rw [Address.large,ks_restore] at hn
  exact hn

include t in
theorem fixed (v : Address.LowFields) :
    (rowDist rows).real (Set.ofPred (switched k R ct d v)) ≤
      Address.factor k d * Address.signs (signedSum k.1 v) := by
  rw [← (raw_law rows).measureReal_eq (p := switched k R ct d v)
    ((Set.to_countable _).measurableSet)]
  let z := loaded S ct 0
  let m := (z.run (backend t z) 0 positive (Native.fixedInput admissible)
    admissible (bounded t z) rows).noise
  have hv : ((m.input + ksTerms stock * sqProxy stock.keySD : NNReal):ℝ) =
      (addressProxy stock:ℝ) := by
    rw [NNReal.coe_add,NNReal.coe_mul,m.input_eq];simp [addressProxy]
  have ht : (Native.keyLaw rows).real (Set.ofPred (Address.large k R ct d v)) ≤
      Address.factor k d * Address.signs (signedSum k.1 v) :=
    Address.both m.ks.finish hv k d (signedSum k.1 v)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans ht
  filter_upwards [Coupled.almost_zero rows] with x hx
  exact fun h => h x hx rfl

include t in
theorem test :
    (Address.testLaw rows).real {p | switched k R ct d p.1 p.2} ≤ Address.price d k := by
  rw [Address.testLaw,Coupled.mean_left (rowDist rows) (switched k R ct d)]
  refine (Finset.expect_le_expect (fun v _ => fixed rows t k R ct d v)).trans ?_
  simp only [Address.signs,← Finset.mul_expect,Finset.expect_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (Address.positive_moment k.1)
    (Address.negative_moment k.1)) (show 0 ≤ Address.factor k d by unfold Address.factor;positivity)).trans_eq ?_
  exact Address.price_eq d k
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

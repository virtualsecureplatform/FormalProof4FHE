module
public import FormalProof4FHE.TFHE.PBSMirrorTranslate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mirror
open Triple.Dormant
open Address (LowFields)
variable (rows : RowLaws stock) (t : Twiddles) (k : Secret) (R : RingTape)
  (ct : Cipher) (r : RowWords) (e : ℕ) (u : LowFields)
local notation "S" => withRing (secret k) R
open Address (factor)

def budget (k : Secret) (e : ℕ) (u : LowFields) :=
  factor k e * Address.signs (signedSum k.1 u) + factor k e * Address.signs (signedSum k.1 (mirror u))

theorem budget_nonneg : 0 ≤ budget k e u := by unfold budget factor Address.signs;positivity

include t in
theorem row_bound :
    (rowDist rows).real {q | trialPair k R ct (blend r q) e u} ≤ budget k e u := by
  rw [← (raw_law rows).measureReal_eq (p := fun q => trialPair k R ct (blend r q) e u)
    ((Set.to_countable _).measurableSet)]
  let z := loaded S ct 0
  let m := (z.run (backend t z) 0 positive (Native.fixedInput admissible)
    admissible (bounded t z) rows).noise
  have hv : ((m.input + ksTerms stock * sqProxy stock.keySD : NNReal):ℝ) =
      (addressProxy stock:ℝ) := by
    rw [NNReal.coe_add,NNReal.coe_mul,m.input_eq]; simp [addressProxy]
  have ht (v : LowFields) :
      (Native.keyLaw rows).real (Set.ofPred (Address.large k R ct e v)) ≤
        factor k e * Address.signs (signedSum k.1 v) :=
    Address.both m.ks.finish hv k e (signedSum k.1 v)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
    ((measureReal_union_le _ _).trans (add_le_add (ht u) (ht (mirror u))))
  filter_upwards [Coupled.almost_zero rows] with x hx
  intro h
  have hh := h (restore r x) hx (restored r x)
  simp only [Address.large,ks_restore] at hh
  exact hh

theorem average : (𝔼 v, budget k e v) ≤ 2 * Address.price e k := by
  let f := fun v => factor k e * Address.signs (signedSum k.1 v)
  have he := Fintype.expect_equiv mirror (fun v => f (mirror v)) f (fun _ => rfl)
  have ht : (𝔼 v, f v) ≤ Address.price e k := by
    simp only [f,Address.signs,← Finset.mul_expect,Finset.expect_add_distrib]
    exact (mul_le_mul_of_nonneg_left (add_le_add (Address.positive_moment k.1)
      (Address.negative_moment k.1)) (show 0 ≤ factor k e by unfold factor;positivity)).trans_eq
        (Address.price_eq e k)
  change (𝔼 v, (f v + f (mirror v))) ≤ _
  rw [Finset.expect_add_distrib,he,two_mul]
  exact add_le_add ht ht
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

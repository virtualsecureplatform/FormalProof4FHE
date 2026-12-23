module
public import FormalProof4FHE.TFHE.PBSAddressSigned
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Address
open Triple.Dormant
/-- The shift need not be smaller than the threshold.
This is used before averaging over all low fields. -/
theorem shifted {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {v : NNReal} (h : HasSubgaussianMGF X v μ) (b y : ℝ) :
    μ.real {x | b ≤ X x + y / 4096} ≤
      Real.exp ((v:ℝ)*2560^2/2 - 2560*b) * Real.exp (5*y/8) := by
  have ht := measure_ge_le_exp_mul_mgf (b - y/4096) (by norm_num : (0:ℝ) ≤ 2560)
    (h.integrable_exp_mul 2560)
  refine (measureReal_mono ?_).trans (ht.trans ((mul_le_mul_of_nonneg_left
    (h.mgf_le _) (Real.exp_pos _).le).trans_eq ?_))
  · exact fun x hx => sub_le_iff_le_add.mpr hx
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

def factor (k : Secret) (d : ℕ) :=
  Real.exp ((addressProxy stock:ℝ)*2560^2/2 - 2560*cutoff k d)

def signs (y : ℝ) := Real.exp (5*y/8) + Real.exp (5*(-y)/8)

theorem both {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {v : NNReal} (h : HasSubgaussianMGF X v μ)
    (hv : (v:ℝ) = addressProxy stock) (k : Secret) (d : ℕ) (y : ℝ) :
    μ.real {x | cutoff k d ≤ |X x + y / 4096|} ≤ factor k d * signs y := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (shifted h (cutoff k d) y) (shifted h.neg (cutoff k d) (-y))).trans_eq ?_))
  · intro x hx
    change cutoff k d ≤ |X x + y / 4096| at hx
    rcases le_abs.mp hx with hu | hu
    · exact Or.inl hu
    right
    change cutoff k d ≤ -(X x) + -y / 4096
    linarith only [hu]
  rw [hv,← mul_add]
  rfl

variable (rows : RowLaws stock) (t : Twiddles) (k : Secret) (R : RingTape) (ct : Cipher)
    (W : SwitchMasks) (d : ℕ) (v : LowFields)
local notation "S" => withRing (secret k) R

include t in
theorem fixed :
    (rowDist rows).real {q | alert d (signal S ct W q v)} ≤
      factor k d * signs (signedSum k.1 v) := by
  rw [← (raw_law rows).measureReal_eq (p := fun q => alert d (signal S ct W q v))
    ((Set.to_countable _).measurableSet)]
  have h : HasLaw (fun x : Tape stock => x none) (Measure.dirac 0) (Native.keyLaw rows) :=
    drawLaw (ν := Measure.dirac 0) rows none
  have hz : ∀ᵐ x ∂Native.keyLaw rows, x none = 0 := by
    rw [← ae_map_iff h.aemeasurable (p := fun z => z = 0) (by simp),h.map_eq]
    simp
  let z := loaded S ct 0
  let m := (z.run (backend t z) 0 positive (Native.fixedInput admissible)
    admissible (bounded t z) rows).noise
  have hv : ((m.input + ksTerms stock * sqProxy stock.keySD : NNReal):ℝ) =
      (addressProxy stock:ℝ) := by
    rw [NNReal.coe_add,NNReal.coe_mul,m.input_eq]; simp [addressProxy]
  have ht : (Native.keyLaw rows).real (Set.ofPred (large k R ct d v)) ≤
      factor k d * signs (signedSum k.1 v) :=
    both m.ks.finish hv k d (signedSum k.1 v)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans ht
  filter_upwards [hz] with x hx
  exact needed t k R ct W x d v hx
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

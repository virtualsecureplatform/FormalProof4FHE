module
public import FormalProof4FHE.TFHE.PBSSpectralProject
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
variable (s : Setup stock) (t : Twiddles) (R : RingTape)
local notation "S" => withRing s R

theorem step (x : Errors stock) (i : RoundIdx) (a : AddressData stock)
    (hk : a.key = s.key) (old : Stored) (j : ℤ) :
    |(Words.projection s.highKey (Words.extend
      (backend t S i a old ((S).block x i))) j:ℝ)| ≤
      13 + highWeight s * allowance (Fourier.digits a i old) (field (offset s) R i) := by
  let n := Precise.numerical t S
  let rows := (S).block x i
  have hm (k : Index) : |(n.cmux i a old (n.generated i rows) false k:ℝ)| ≤
      allowance (Fourier.digits a i old) (field (offset s) R i) := by
    have he := cmux t i a old (n.generated i rows) k
    rw [hk,show column (selector (s.key i)) (n.generated i rows) false = _ from masks s t R x i] at he
    exact he
  have hp := projection s _ j _ hm (n.cmux_bound i a old (n.generated i rows) true)
  change |(Words.projection s.highKey (Words.extend (n.backend i a old rows)) j:ℝ)| ≤ _
  rw [Numerical.backend,extend_add,project_add,Int.cast_add]
  refine ((abs_add_le _ _).trans (add_le_add
    (contribution_le _ (n.key_bound i rows) _ _ _) hp)).trans ?_
  rw [Nat.cast_zero,mul_zero,zero_add]
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

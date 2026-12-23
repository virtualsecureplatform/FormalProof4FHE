module
public import FormalProof4FHE.TFHE.PBSAggregateProjection
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Aggregate
open Triple.Dormant Energy

/-- The setup always uses the same numerical error allowance. The two
tail parameters and the projected rounding threshold may depend on the
primitive secret weights, before inspecting any ciphertext or row. -/
structure Certificate where
  limits : Limits
  projectionBits : ℕ
  rowBits : ℕ

namespace Certificate
variable (c : Certificate)
def rounding := allowance c.limits c.projectionBits
def reserve := outputBudget stock joint.units c.rounding (1/c.limits.d)
def accepts := fits c.rowBits c.reserve proxy
def probability : ℝ := 331/2^54 + 511*(2/2^c.projectionBits + 1/2^(c.rowBits+1))
end Certificate

def uniform44 : Certificate := ⟨joint,56,54⟩
def typical : Certificate := ⟨⟨338,607,48⟩,59,57⟩
def middle : Certificate := ⟨⟨356,629,48⟩,55,53⟩
def upper : Certificate := ⟨⟨376,654,48⟩,51,48⟩
def outer : Certificate := ⟨⟨409,694,48⟩,44,40⟩

theorem accepts : uniform44.accepts ∧ typical.accepts ∧ middle.accepts ∧ upper.accepts ∧
    outer.accepts := by decide +kernel

theorem cost44 : uniform44.probability ≤ 1/2^44 := by
  norm_num [uniform44,Certificate.probability]

theorem cost48 : typical.probability + middle.probability * (1/2^4) +
    upper.probability * (1/2^10) + outer.probability * (1/2^20) ≤ 1/2^45 := by
  norm_num [typical,middle,upper,outer,Certificate.probability]

variable (c : Certificate) (s : Setup stock) (t : Twiddles) (r : RowWords)
theorem fixed_issue (v : Vector) (j : Fin 2048) (hk : FitsKey c.limits s) (ha : ActiveKey s) :
    (𝔼 U, flag (issue c.rounding (reference s v j (keyErrors r) t) U)) ≤
      2/2^c.projectionBits + 9/2^63 := by
  let p := reference s v j (keyErrors r) t
  have hp : FitsKey c.limits p.s := ⟨hk.low,hk.high⟩
  have hu : ActiveKey p.s := ha
  have h := add_le_add (projection_bound p c.projectionBits hp) (heavy_bound p hu)
  rw [← Finset.expect_add_distrib] at h
  refine le_trans ?_ (h.trans ?_)
  · apply Finset.expect_le_expect
    exact fun _ _ => flag_union id
  rw [add_assoc]
  exact add_le_add le_rfl (by norm_num)

end Aggregate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

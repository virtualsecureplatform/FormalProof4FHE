module
public import FormalProof4FHE.HasteBoots.RectangularRequestLookup
public import FormalProof4FHE.HasteBoots.RadixLookupSources
@[expose] public section

/-! Install the literal native digit/borrow slots, public modulus-digit tables
and full physical active range in the comparison parameters. Existing prover
callbacks, extension basis and repeated-pair schedule remain unchanged. -/
namespace FormalProof4FHE.HasteBoots.RadixComparisonParameters
open OracleSpec OracleComp
noncomputable section

/-- Every original digit and borrow source is covered by a native comparison
triple; the final borrow is covered by the final digit's outgoing slot. -/
theorem slots_cover {d : ℕ} (positive : 0 < d) (source : Fin (2*d+1)) :
    ∃ limb : Fin d, ∃ column : Fin 3, RadixLookupSources.comparisonSlots limb column = source := by
  by_cases digit : source.val < d
  · refine ⟨⟨source.val,digit⟩,0,?_⟩
    apply Fin.ext
    rfl
  · have borrow : d ≤ source.val := Nat.le_of_not_gt digit
    by_cases last : source.val = 2*d
    · refine ⟨⟨d-1,by omega⟩,2,?_⟩
      apply Fin.ext
      change d+(d-1)+1 = source.val
      omega
    · refine ⟨⟨source.val-d,by have := source.isLt; omega⟩,1,?_⟩
      apply Fin.ext
      change d+(source.val-d) = source.val
      omega

variable {q e padding c row d radix : ℕ} [Fact q.Prime]
  {K Message Memory Cfg Input Digest SourceMemory HelperMemory : Type}
  [Field K] [Algebra (ZMod q) K] {repetitions : Fin d → ℕ}
  {mode : MixedWidthSharedLookupPCSAlgebra.Mode}

/-- Trusted public comparison data is fixed before any sampled pair. Prover
multiplicities and driver callbacks are preserved from the raw parameters. -/
def configure (raw : RectangularRequestLookup.Parameters (ZMod q) K Message Memory Cfg Input Digest SourceMemory HelperMemory
    e padding c row (2*d+1) d (fun _ => 3) (fun _ => radix*2) repetitions mode) :=
  {raw with
    slots := RadixLookupSources.comparisonSlots
    coverage := slots_cover raw.requestsPositive
    active := fun _ => 2^(c+row)
    inactive := fun _ => 0
    logicalShape := fun _ => Nat.add_zero _
    fullShape := fun _ _ => rfl
    tables := fun limb => RadixLookupSources.publicTable q radix (RadixCanonicity.modulusDigit q radix limb.val)}

variable (raw : RectangularRequestLookup.Parameters (ZMod q) K Message Memory Cfg Input Digest SourceMemory HelperMemory
    e padding c row (2*d+1) d (fun _ => 3) (fun _ => radix*2) repetitions mode)

theorem slots : (configure raw).slots = RadixLookupSources.comparisonSlots := rfl

theorem tables : (configure raw).tables = fun limb =>
    RadixLookupSources.publicTable q radix (RadixCanonicity.modulusDigit q radix limb.val) := rfl

theorem full (limb : Fin d) : (configure raw).active limb = 2^(c+row) := rfl

theorem inactive (limb : Fin d) : (configure raw).inactive limb = 0 := rfl

/-- Installing trusted public lookup data does not alter the prover's driver. -/
theorem driver : (configure raw).driver = raw.driver := rfl

theorem multiplicities : (configure raw).multiplicities = raw.multiplicities := rfl

theorem basis : (configure raw).basis = raw.basis := rfl

end
end FormalProof4FHE.HasteBoots.RadixComparisonParameters

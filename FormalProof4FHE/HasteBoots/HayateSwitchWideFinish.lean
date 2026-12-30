module
public import FormalProof4FHE.HasteBoots.HayateSwitchWideBuffer

@[expose] public section
/-! Execute the scalar tile reduction. Only the first five lanes
load the wrapped buffers. The sixth uses the direct pair alone. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

def finalize (s : Buffer) :=
  Code.evaluate (Code.plain calls) Code.goldAccFinish 45 [pack s]

theorem finalize_field (s : Buffer) (k : Fin 6) :
    (finalize s).map (fun c => field c k) = some (.word (output s k).val) := by
  rw [finalize,calls_eq]
  fin_cases k <;> rfl

theorem finalize_run (s : Buffer) :
    (finalize s).map unpackRow = some (output s) := by
  have ok := finalize_field s
  cases e : finalize s with
  | none => have h := ok 0; rw [e] at h; cases h
  | some c =>
    refine congrArg some (unpack_eq _ _ fun k => ?_)
    have h := ok k
    rw [e] at h
    exact Option.some.inj h

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

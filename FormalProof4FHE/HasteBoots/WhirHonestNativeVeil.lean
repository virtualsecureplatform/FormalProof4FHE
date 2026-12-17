module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeFold

@[expose] public section
/-! Serialize the combined VEIL tail and the folded blinding term from the individual pads. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeVeil
open WhirGoldFour (K)
open WhirAuxLinear (combine poly)
open WhirHonestNativeFold (blind)
open WhirClaimWords (encode decoded)
open WhirMultiProof (Quartic extValue)
open WhirVeilOffsets (suffix)
open WhirMainStages (tailOf)
open Finset
noncomputable section

abbrev Tail := Fin 228 → K

variable {r : ℕ} (t : Fin r → K) (u : Tail) (v : Fin r → Tail)
    (pad : K) (pads : Fin r → K)

def coeff (i : Fin 228) := u i + ∑ j, t j * v j i
def wire (i : Fin 228) := encode (coeff t u v i) (fun _ => false)
def otp := encode (pad + ∑ j, t j * pads j) (fun _ => false)
def bytes := suffix (otp t pad pads) (wire t u v)

theorem rhs : extValue (otp t pad pads) = pad + ∑ j, t j * pads j :=
  decoded ..

theorem decode : tailOf (bytes t u v pad pads) = coeff t u v := by
  unfold bytes suffix
  rw [WhirMainStages.decoded]
  exact funext (fun _ => decoded ..)

theorem linear (z : K) : (poly (coeff t u v)).eval z =
    blind t (combine u) (fun j => combine (v j)) z := by
  rw [WhirAuxLinear.evaluate]
  simp only [combine,coeff,blind,mul_add,mul_sum,sum_add_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeVeil

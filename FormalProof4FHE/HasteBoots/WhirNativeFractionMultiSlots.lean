module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMultiTerms

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMultiSlots

open WhirUsedSources (count)
open WhirHonestNativeAllocation (mult)
open WhirHonestNativeJob (job)
open WhirHonestNativeSchema (blind switchBank)
open WhirNativeFractionGateLocations (leftWidth rightWidth)
open NativeRootMessage (Digest)
noncomputable section

variable (a : Fin 18 → Digest) (b : Fin 25 → Digest)
local notation "D" => blind a
local notation "E" => switchBank b
local notation "J" => job D E

theorem left : (J).layout.plan.left.stage.mult.val+1 = 131 + count (D).bank := by
  change mult D 0 + 1 = _
  rw [mult,WhirGkrTerminal.size,leftWidth]
  change 0 + 3*18 + 2*20 + (count (D).bank + 2*18) + 1 = _
  omega

theorem right : (J).layout.plan.right.stage.mult.val+1 = 262230 + count (E).bank := by
  change mult E (2^18) + 1 = _
  rw [mult,WhirGkrTerminal.size,rightWidth]
  change 2^18 + 3*13 + 2*10 + (count (E).bank + 2*13) + 1 = _
  omega

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMultiSlots

module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPbsPublic

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPbsSlots

open WhirUsedSources (Bank Id rep arity)
open WhirLiftSource (Rep Target)
open WhirGkrTerminal (Data)
open WhirLookupRegistration (Setup)
open WhirHonestNativeAllocation (mult)
open WhirHonestNativeJob (job space)
open WhirStageAllocation (leftSlot rightSlot)
open WhirHonestNativeSchema (blind switchBank)
open WhirNativeFractionGateLocations (leftWidth rightWidth)
open NativeRootMessage (Digest)
noncomputable section

/-- The number of alias checks depends on equality of the registry
digests. Each such check replaces exactly one lift equation. -/
theorem coverage {s : Setup} (d : Data s) :
    WhirUsedSources.count d.bank + Fintype.card (Target d) =
      d.bank.size * (d.shape.extra + (4+d.shape.extra)) := by
  have card : Fintype.card (Rep d) = ∑ i, if rep d.bank i = i then 1 else 0 := by
    rw [Finset.sum_boole,Fintype.card_subtype,Nat.cast_id]
  rw [Fintype.card_prod,Fintype.card_fin,card,Finset.sum_mul]
  unfold WhirUsedSources.count
  rw [← Finset.sum_add_distrib]
  have each (i : Id d.bank) :
      arity d.bank i + (if rep d.bank i = i then 1 else 0) * (4+d.shape.extra) =
        d.shape.extra + (4+d.shape.extra) := by
    unfold arity
    split <;> simp
  simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

variable (a : Fin 18 → Digest) (b : Fin 25 → Digest)
local notation "D" => blind a
local notation "E" => switchBank b
local notation "J" => job D E
local notation "S" => space D E

theorem left : (leftSlot J S).val = 203 := by
  change mult D 0 + 1 + Fintype.card (Target D) = _
  have eq : WhirUsedSources.count (D).bank + Fintype.card (Target D) = 72 := coverage D
  rw [mult,WhirGkrTerminal.size,leftWidth]
  change 0 + 3 * 18 + 2 * 20 + (WhirUsedSources.count (D).bank + 2*18) + 1 + _ = _
  omega

theorem right : (rightSlot J S).val = 262330 := by
  change mult E (2^18) + 1 + Fintype.card (Target E) = _
  have eq : WhirUsedSources.count (E).bank + Fintype.card (Target E) = 100 := coverage E
  rw [mult,WhirGkrTerminal.size,rightWidth]
  change 2^18 + 3 * 13 + 2 * 10 + (WhirUsedSources.count (E).bank + 2*13) + 1 + _ = _
  omega

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPbsSlots

module
public import FormalProof4FHE.HasteBoots.WhirHonestEncodedWriter

@[expose] public section
/-! Test the unmasked denominator already written for each top row.
Its vanishing is equivalent to a zero denominator somewhere below it. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDenominators
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirHonestPointers (Plan top)
open WhirHonestChainWriter (Flags write header product initial leaves)
open WhirHonestFractionWords (word rootNonzero)
open WhirTopFraction (Row cells slot)
open WhirGkrRewind (tree)
open WhirGkrTree (Nonzero descend)
open WhirAuxBuilder (unmask)
open WhirClaimWords (decoded)
open WhirHonestRetries (Accepted ValidPadding)
open WhirHonestPadding (Avoids)
open WhirOtp (Memory)
noncomputable section

variable {s : Setup} {n m r : ℕ} (c : Chain s n m) (a : Memory)
    (x : Plan s r) (f : Flags s)

def Good := ∀ i : Row s, unmask a (cells s (write c a x f).stage.top i).den ≠ 0

theorem value (i : Row s) :
    let t := tree (leaves c x) 0 (Nat.zero_le _)
    unmask a (cells s (write c a x f).stage.top i).den =
      t i 1 (false,()) * t i 1 (true,()) := by
  simp only [write,header,product,initial,unmask,cells,slot,word,top,decoded,add_sub_cancel_right]
  simp only [show (2 : Fin 4).val = 2 from rfl,show (2 : Fin 7).val = 2 from rfl,
    show (3 : Fin 4).val = 3 from rfl,show (3 : Fin 7).val = 3 from rfl,add_sub_cancel_right]
  rfl

theorem exact_row (i : Row s) :
    unmask a (cells s (write c a x f).stage.top i).den ≠ 0 ↔ Nonzero (leaves c x) i := by
  rw [value]
  constructor
  · intro nz
    apply (descend (leaves c x) i _).1
    rintro ⟨b,⟨⟩⟩
    cases b
    · exact left_ne_zero_of_mul nz
    · exact right_ne_zero_of_mul nz
  · intro nz
    have root := rootNonzero (leaves c x) i nz
    exact mul_ne_zero (root _) (root _)

theorem exact_tree : Good c a x f ↔ ∀ i, Nonzero (leaves c x) i :=
  forall_congr' (exact_row c a x f)

theorem criterion (ok : Accepted c.stage.draws) :
    Good c a x f ↔ Avoids x c.stage.draws :=
  (exact_tree c a x f).trans (WhirHonestPadding.criterion x c.stage.draws ok)

theorem automatic (ok : Accepted c.stage.draws) (pad : ValidPadding x) :
    Good c a x f :=
  (criterion c a x f ok).mpr (WhirHonestPadding.automatic _ _ pad)

end
end FormalProof4FHE.HasteBoots.WhirHonestDenominators

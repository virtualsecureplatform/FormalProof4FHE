module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsOps
public import FormalProof4FHE.HasteBoots.HayateSwitchBuffer

@[expose] public section
/-! Column normalization commutes with row-major unpacking, including
the zero used for an out-of-range index. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024


open Wire
open WhirMultiProof (Raw raw baseValue)

namespace Serialize

def word (x : Raw) : Raw := ⟨(baseValue x).val,(ZMod.val_lt _).trans (by decide)⟩

theorem zero : word 0 = 0 := by
  rfl

def columns {w : ℕ} (f : ℕ → Column w) : ℕ → Column w :=
  fun i => word ∘ f i

theorem unpack_eq (w : ℕ) (ids : List ℕ) (xs : List Raw) :
    columns (unpack w ids xs) = unpack w ids (xs.map word) := by
  funext i j
  simp only [columns,Function.comp_apply,unpack,List.getElem?_map]
  cases xs[w * ids.idxOf i + j.val]? with
  | none => exact zero
  | some _ => rfl

end Serialize
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

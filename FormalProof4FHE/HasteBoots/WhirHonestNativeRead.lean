module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSymbols

@[expose] public section
/-! Connect physical table addresses to the polynomial representation for every row. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeRead
open InputIndexedOracle
open NativeRootMessage (Digest)
open WhirHonestNativeSymbols (Source polys opened mask pos read all maskValue)
open WhirHonestNativeRows (Stored)
open WhirHonestNativeTables (Shape make)
open WhirTableRows (globalRow address recover concatenate groups)
open WhirTableWire (Layout layout)
open WhirLiftCache (Block)
open WhirHonestCompleteTables (src)
noncomputable section

variable {m r : ℕ}

theorem recoverAt (l : Layout m r) (o : ∀ i, ℕ → Block (l.tables.rows i) 1)
    (i : Fin m) (j : Fin (l.tables.rows i)) (b : ℕ) :
    let p := (layout l).row ((globalRow l.tables i j).cast l.total)
    concatenate l.tables l.valid o p.1 b p.2 = o i b j := by
  let f := fun p : Σ t, Fin ((WhirTableRows.group l.tables l.valid t).rows) =>
    concatenate l.tables l.valid o p.1 b p.2
  change f ((groups l.tables l.valid).row (globalRow l.tables i j)) = _
  rw [address]
  exact recover l.tables l.valid o i b j

variable (a : Source r) (s : Shape m r) (w : World) (ctx : Digest)
local notation "L" => make s w ctx (opened a s)

set_option maxRecDepth 4096 in
theorem stored : Stored (polys a) (layout L) (src L (opened a s) (mask a)) := by
  refine ⟨maskValue a,?_⟩
  intro i b k
  obtain ⟨j,t,rfl⟩ := all s i
  have eq := recoverAt L (opened a s) j t b.val
  apply Eq.trans _ (read a s j t b k)
  exact congrArg (fun f : Fin 2 → WhirMultiProof.Raw => WhirPulled.lift (WhirMultiProof.baseValue (f k))) eq

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeRead

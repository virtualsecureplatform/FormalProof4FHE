module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeGroupLayout

@[expose] public section
/-! Recover global row positions from the slot order chosen by the verifier. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeGroupAddress
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeRegistry (main left rowStart)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestNativePhysical (sizes)
open WhirHonestNativeGroups (fields tag width atSlot located start)
open WhirHonestNativeGroupLayout (rows)
open WhirTableSlots (count slot Valid member table)
open WhirTableRows (offset height group)
noncomputable section

def base : Fin 3 → ℕ := ![0,84,180]
def heights (j : Fin 3) (k : Fin (width j)) := sizes (atSlot j k)

theorem sum (j : Fin 3) : ∑ k, heights j k = rows j := by
  rw [← List.sum_ofFn]
  revert j
  decide

theorem shift (j : Fin 3) (k : Fin (width j)) :
    rowStart (atSlot j k) = base j + offset (heights j) k := by
  unfold rowStart offset
  simp only [← List.sum_ofFn]
  revert j
  decide

private theorem transport {n m : ℕ} (e : n = m) (f : Fin n → ℕ) (g : Fin m → ℕ)
    (h : ∀ s, f s = g (s.cast e)) :
    (∑ s, f s) = ∑ s, g s ∧ ∀ s, offset f s = offset g (s.cast e) := by
  subst m
  have eq : f = g := funext h
  subst g
  exact ⟨rfl,fun _ => rfl⟩

variable (t : Trusted) (x y : Ciphertext 728) (w : World) (lc : Digest)
local notation "T" => main t x y w lc
variable (validity : Valid (main t x y w lc) (2^39)) (i : Fin 41)

theorem slotTable (s : Fin (count T i)) :
    table T validity i s = atSlot (tag i) (s.cast (fields t x y w lc i).2.1) := by
  obtain ⟨key,sl⟩ := member T validity i s
  have same := validity.agree (table T validity i s) i key
  rw [(fields t x y w lc _).2.1,(fields t x y w lc i).2.1] at same
  have inj : ∀ a b, width a = width b → a = b := by decide
  have eq := inj _ _ same
  have low := (WhirHonestNativeGroups.bounds (table T validity i s)).1
  rw [(fields t x y w lc _).2.2,eq] at sl
  rw [eq] at low
  apply Fin.ext
  change (table T validity i s).val = start (tag i) + s.val
  omega

theorem positions :
    (group T validity i).rows = rows (tag i) ∧ ∀ s : Fin (count T i),
      rowStart (table T validity i s) = base (tag i) + offset (height T validity i) s := by
  have tr := transport (fields t x y w lc i).2.1 (height T validity i) (heights (tag i))
    (fun s => by rw [height,slotTable]; rfl)
  refine ⟨tr.1.trans (sum _),fun s => ?_⟩
  rw [slotTable,shift,tr.2]
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeGroupAddress

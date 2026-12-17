module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeResult
public import FormalProof4FHE.HasteBoots.WhirHonestNativePhysical
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSide

@[expose] public section
/-! Build v13 grouped blind rotation commitments from the native polynomial rows.
The table index always refers to the pre-deduplication registry. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeRegistry
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativePhysical (rows sizes total base)
open WhirHonestNativeTables (Shape)
open WhirHonestNativeSymbols (Source pos elem atPoint block)
open WhirHonestNativeSources (nonce)
open WhirHonestNativeSlots (switching)
open WhirHonestNativeResult (Roots)
open WhirPbsRows (Ciphertext)
open WhirJointSource (Values)
noncomputable section

def left : Shape 41 186 :=
  ⟨sizes,total,by decide,by intro i; unfold sizes; split <;> decide⟩

def right : Shape 25 25 :=
  ⟨fun _ => 1,by simp,by decide,fun _ => by decide⟩

def plain {r : ℕ} (v : Values r) : Source r := ⟨v,0,0,0,0,0⟩

def sourceSlot (i : Fin 18) : Fin 41 :=
  if h : i.val < 16 then ⟨i.val,by omega⟩ else ⟨i.val+23,by omega⟩

theorem count (i : Fin 18) : left.rows (sourceSlot i) = 3 := by
  revert i
  decide

def rowStart (i : Fin 41) := ∑ j : Fin i.val, sizes (Fin.castLE i.isLt.le j)

theorem offsets : ∀ i : Fin 18, rowStart (sourceSlot i) = base i := by
  unfold rowStart
  simp only [← List.sum_ofFn]
  decide

theorem position (i : Fin 18) (j : Fin (left.rows (sourceSlot i))) :
    (pos left (sourceSlot i) j).val = base i + j.val := by
  rw [pos,Fin.val_cast,finSigmaFinEquiv_apply]
  exact congrArg (· + j.val) (offsets i)

variable (t : Trusted) (x y : Ciphertext 728) (w : World) (lc rc : Digest)

def smallRows : Values 25 := fun i k => switching (if k < 2048 then nonce t x y k else 0) i

open WhirLiftCache (Block column bound)
open WhirHonestTree (root digest)
open WhirMultiProof (Descriptor)
open WhirClaimWords (word)

def symbols {n : ℕ} (v : Values n) (i : ℕ) : Block n 1 :=
  fun j k => word (elem (v j) 0 (atPoint (block i) k)) false

def tree {n : ℕ} (v : Values n) := root w (column lc) (symbols v) 19

def witnessRows : Values 84 := fun i => rows t x y ⟨i.val,by omega⟩
def flags : Values 6 := fun i => rows t x y ⟨180+i.val,by omega⟩
def evaluationKey : Values 96 := fun i => WhirHonestNativePhysical.keyRow t i.val

theorem key_row (i : Fin 96) :
    rows t x y ⟨84+i.val,by omega⟩ = evaluationKey t i := by
  funext k
  unfold rows
  dsimp only
  rw [dite_eq_right (by omega),dite_eq_right (by omega),dite_eq_right (by omega),
    dite_eq_left (by omega),Nat.add_sub_cancel_left]
  rfl

def group (i : Fin 41) : Descriptor :=
  if h : i.val < 23 then
    ⟨tree w lc (witnessRows t x y),⟨i.val,by omega⟩,23⟩
  else if h' : i.val < 39 then
    ⟨tree w lc (evaluationKey t),⟨i.val-23,by omega⟩,16⟩
  else ⟨tree w lc (flags t x y),⟨i.val-39,by omega⟩,2⟩

def main : WhirTableSlots.Tables 41 :=
  ⟨lc,sizes,fun i => digest w (bound lc (group t x y w lc i)),group t x y w lc⟩

def rotation := (main t x y w lc).commit ∘ sourceSlot

def binding : Roots where
  coefficients := fun i => (main t x y w lc).commit ⟨i.val,by omega⟩
  inputs := fun i => (main t x y w lc).commit ⟨21+i.val,by omega⟩
  accumulators := fun i => (main t x y w lc).commit ⟨17+i.val,by omega⟩

def keyRoots (i : Fin 16) := digest w (bound lc
  ⟨tree w lc (evaluationKey t),⟨i.val,by omega⟩,16⟩)

theorem fixed_key (i : Fin 16) :
    (main t x y w lc).commit ⟨23+i.val,by omega⟩ = keyRoots t w lc i := by
  change digest w (bound lc (group t x y w lc _)) = _
  unfold group
  dsimp only
  rw [dite_eq_right (by omega),dite_eq_left (by omega)]
  simp only [Nat.add_sub_cancel_left,keyRoots]

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeRegistry

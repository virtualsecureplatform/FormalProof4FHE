module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeGroupAddress

@[expose] public section
/-! Serialize grouped columns in physical row order, including arbitrary row tails. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeGroupSlice
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeRegistry (main left)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeGroups (tag)
open WhirHonestNativeGroupLayout (rows)
open WhirHonestNativeGroupAddress (base positions)
open WhirHonestNativeSymbols (Source pos opened elem atPoint block)
open WhirTableSlots (Valid table)
open WhirTableRows (offset height group concatenate select)
open WhirLiftCache (column Block)
noncomputable section

theorem room (j : Fin 3) : base j + rows j ≤ 186 := by revert j; decide

def index (j : Fin 3) (k : Fin (rows j)) : Fin 186 :=
  ⟨base j + k.val,(Nat.add_lt_add_left k.isLt _).trans_le (room j)⟩

theorem position (i : Fin 41) (j : Fin (left.rows i)) :
    (pos left i j).val = WhirHonestNativeRegistry.rowStart i + j.val := by
  rw [pos,Fin.val_cast,finSigmaFinEquiv_apply]
  rfl

private theorem positionAt {n : ℕ} (f : Fin n → ℕ) (s : Fin n) (j : Fin (f s)) :
    (finSigmaFinEquiv (n := f) ⟨s,j⟩).val = offset f s + j.val := by
  rw [finSigmaFinEquiv_apply]
  rfl

variable (a : Source 186)

def slice (j : Fin 3) (b : ℕ) : Block (rows j) 1 := fun k l =>
  WhirClaimWords.word (elem (a.rows (index j k)) (a.tails (index j k)) (atPoint (block b) l)) false

variable (t : Trusted) (x y : Ciphertext 728) (w : World) (lc : Digest)
local notation "T" => main t x y w lc
variable (v : Valid (main t x y w lc) (2^39)) (i : Fin 41)

theorem physical (b : ℕ) (k : Fin (group T v i).rows) :
    concatenate T v (opened a left) i b k =
      slice a (tag i) b (k.cast (positions t x y w lc v i).1) := by
  obtain ⟨⟨s,j⟩,rfl⟩ := (finSigmaFinEquiv (n := height T v i)).surjective k
  refine (select T v (opened a left) i b s j).trans ?_
  have h : pos left (table T v i s) j =
      index (tag i) ((finSigmaFinEquiv (n := height T v i) ⟨s,j⟩).cast
        (positions t x y w lc v i).1) := by
    apply Fin.ext
    exact (position (table T v i s) j).trans
      (((congrArg (· + j.val) ((positions t x y w lc v i).2 s)).trans
        (Nat.add_assoc _ _ _)).trans (congrArg (base (tag i) + ·)
          (positionAt (height T v i) s j).symm))
  exact congrArg (fun r : Fin 186 => fun l : Fin 2 =>
    WhirClaimWords.word (elem (a.rows r) (a.tails r) (atPoint (block b) l)) false) h

private theorem encode {n m : ℕ} (e : n = m) (f : Block n 1) (g : Block m 1)
    (h : ∀ k, f k = g (k.cast e)) (ctx : Digest) (b : ℕ) :
    column ctx b f = column ctx b g := by
  subst m
  rw [show f = g from funext h]

theorem bytes (b : ℕ) :
    column lc b (concatenate T v (opened a left) i b) = column lc b (slice a (tag i) b) :=
  encode (positions t x y w lc v i).1 _ _ (physical a t x y w lc v i b) lc b
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeGroupSlice

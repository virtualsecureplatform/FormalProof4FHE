module
public import FormalProof4FHE.HasteBoots.HayatePackedPublic
public import FormalProof4FHE.HasteBoots.HayatePackedFactors
public import FormalProof4FHE.HasteBoots.HayateKeyMap

@[expose] public section
/-!
# Switching inputs and the shared thirteen-term product

The key supplies concatenated NTT-domain polynomials. Each gate
contributes the coefficients of its thirteen digits and one
increment. Both halves reconstruct the negated mask of the
handoff accumulator.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedSwitching

open HayateRadix (F)
open HayateAffine (Public variableAt literal transform)
open HayatePackedSource (Cells replace compile)
open HayatePackedOrder (small halves)
open HayatePackedPublic (key)
open HayateLocations (Version coordinate keyCount keyDigit increment switchingKey)
open HayateKeyMap (Term digit value reconstructed)
open HayateTransform (Index Pair Key ntt)
open HayateMatrix (Source)
open HayateHadamard (Data)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {k : ℕ} (v : Version) (sk : Key)

def words (sk : Key) (j : Fin 13) (l : ℕ) : F :=
  if h : l < 2^11 then
    let a := small.symm ⟨l,h⟩
    ntt (sk j a.1) a.2
  else 0

theorem concatenated (j : Fin 13) (b : Bool) (i : Index) :
    words sk j (coordinate b i).val = ntt (sk j b) i := by
  rw [← HayatePackedOrder.short]
  simp only [words,Fin.isLt,↓reduceDIte,Fin.eta,Equiv.symm_apply_apply]

def pub (v : Version) (k : ℕ) (sk : Key) := (key v k).assign (words sk)

variable (g : Fin k) (b : Bool) (i : Index)

@[simp] theorem free_digit (j : Fin 13) :
    replace (pub v k sk) (digit g b j i) = digit g b j i := by
  apply (key v k).free
  simp only [key,keyDigit]
  split <;> omega

@[simp] theorem free_value :
    replace (pub v k sk) (value g b i) = value g b i := by
  apply (key v k).free
  simp only [key,increment]
  split <;> omega

theorem fixed (k : ℕ) (b : Bool) (j : Fin 13) (i : Index) :
    replace (pub v k sk) (variableAt (switchingKey v k j) (coordinate b i)) =
      literal (ntt (sk j b) i) := by
  rw [← HayatePackedPublic.key_slot,← concatenated]
  exact (key v k).fixed _ _ _

def input (g : Fin k) (acc : Pair) : Source (keyCount k) 11 8 :=
  compile (halves fun b i => reconstructed g b i - literal (-acc false i))

theorem input_cell (acc : Pair) :
    HayateAffine.zero (pub v k sk) (input g acc) (reconstructed g b i)
      (literal (-acc false i)) := by
  apply HayatePackedSource.residual _ _ (small (b,i))
  simp only [HayatePackedOrder.half,map_sub,reconstructed,map_sum,map_smul,
    free_digit,HayatePackedSource.const]

def left (g : Fin k) (j : Fin 13) : Cells (keyCount k) 11 8 :=
  halves fun b => transform (digit g b j)

def right (v : Version) (k : ℕ) (j : Fin 13) : Cells (keyCount k) 11 8 :=
  halves fun b i => variableAt (switchingKey v k j) (coordinate b i)

def target (g : Fin k) : Cells (keyCount k) 11 8 := halves fun b => transform (value g b)

def product (v : Version) (size : k+1 ≤ 1024) : Data (keyCount (k+1)) 11 7 13 k :=
  HayatePackedFactors.sum size left (right v _) target

theorem cell (size : k+1 ≤ 1024) (g : Fin (k+1)) (b : Bool) (i : Index) :
    HayateAffine.sum (pub v (k+1) sk) (product v size) g
      (fun j => transform (digit g b j) i)
      (fun j => literal (ntt (sk j b) i)) (transform (value g b) i) := by
  apply HayatePackedFactors.shared _ _ _ _ _ _ (small (b,i))
  · intro j
    simp only [left,HayatePackedOrder.half,HayatePackedSource.ntt,free_digit]
  · intro j
    simp only [right,HayatePackedOrder.half,fixed]
  simp only [target,HayatePackedOrder.half,HayatePackedSource.ntt,free_value]

end
end FormalProof4FHE.HasteBoots.HayatePackedSwitching

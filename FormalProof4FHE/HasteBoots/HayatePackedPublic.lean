module
public import FormalProof4FHE.HasteBoots.HayatePackedOrder
public import FormalProof4FHE.HasteBoots.HayateGeometryAddresses

@[expose] public section
/-!
# Public-key rows in the packed checks

Only the contiguous key interval is pinned. In the standalone
fused order this interval ends before the borrow rows. All the
other rows are variables of the affine check.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedPublic

open HayateRadix (F)
open HayateAffine (Expr Public literal variableAt pinnedRows)
open HayatePackedSource (replace private_row public_row)
open HayateLocations (Version count keyCount perGate publicKey switchingKey)
open HayateBundles (Code Matrix)
open HayateRouting (publicRow)
open scoped Classical
noncomputable section

variable {r n d w k : ℕ}

structure Region (r n : ℕ) where
  start : ℕ
  fits : start+n ≤ r

namespace Region
variable (p : Region r n) (rows : Fin n → ℕ → F)

def slot (i : Fin n) : Fin r := ⟨p.start+i.val,by have := p.fits; omega⟩

def assign : Public r := fun i =>
  if h : p.start ≤ i.val ∧ i.val < p.start+n then some (rows ⟨i.val-p.start,by omega⟩)
  else none

theorem inside (i : Fin n) : p.assign rows (p.slot i) = some (rows i) := by
  have h : p.start ≤ (p.slot i).val ∧ (p.slot i).val < p.start+n := by
    simp [slot]
  rw [assign,dite_eq_left h]
  simp [slot]

theorem outside (i : Fin r) (h : i.val < p.start ∨ p.start+n ≤ i.val) :
    p.assign rows i = none := by
  rw [assign,dite_eq_right (by omega)]

theorem pins (c : Code w d) (ys : Matrix w r) :
    pinnedRows d (p.assign rows) c ys ↔ ∀ i, publicRow c ys (p.slot i) (rows i) := by
  refine ⟨fun h i => h _ _ (p.inside rows i),?_⟩
  intro h i a eq
  unfold assign at eq
  split at eq
  · next bounds =>
    let j : Fin n := ⟨i.val-p.start,by omega⟩
    have place : p.slot j = i := Fin.ext (by simp only [slot,j]; omega)
    have val : rows j = a := Option.some.inj eq
    rw [← val,← place]
    exact h j
  contradiction

theorem fixed (i : Fin n) (l : Fin (2^d)) :
    replace (p.assign rows) (variableAt (p.slot i) l) = literal (rows i l.val) :=
  public_row _ _ _ (p.inside rows i)

theorem free (i : Fin r) (l : Fin (2^d)) (h : i.val < p.start ∨ p.start+n ≤ i.val) :
    replace (p.assign rows) (variableAt i l) = variableAt i l :=
  private_row _ _ _ (p.outside rows i h)

end Region

def main (v : Version) (k : ℕ) : Region (count v k) 96 :=
  ⟨if v = .fused ∧ k = 1 then 60 else perGate v*k,by
    unfold count
    split
    · next eq => rw [eq.1,eq.2]; decide
    exact le_rfl⟩

def key (v : Version) (k : ℕ) : Region (keyCount k) 13 :=
  ⟨if v = .fused ∧ k = 1 then 14 else 26*k,by unfold keyCount; split <;> omega⟩

theorem key_slot (v : Version) (k : ℕ) (i : Fin 13) :
    (key v k).slot i = switchingKey v k i := rfl

theorem main_slot (v : Version) (k : ℕ) (half : Bool) (j : Fin 8) (b : Bool) (a : Fin 3) :
    (main v k).slot
      ⟨6*(8*HayateLocations.side half+j.val)+3*HayateLocations.side b+a.val,by
        have := HayateLocations.side_le b
        have := HayateLocations.side_le half
        omega⟩ = publicKey v b k half j a := by
  apply Fin.ext
  simp only [main,Region.slot,publicKey]
  omega

end
end FormalProof4FHE.HasteBoots.HayatePackedPublic

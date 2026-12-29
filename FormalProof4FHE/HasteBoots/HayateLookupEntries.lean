module
public import FormalProof4FHE.HasteBoots.HayateLookupTables

@[expose] public section
/-!
# Exact coverage of all six kinds of public lookup table
-/
namespace FormalProof4FHE.HasteBoots.HayateLookupEntries

open WhirMultiProof (Raw baseValue)
open HayateRadix (p outgoing)
open HayateBase (up)
open HayateGoldSix (K)
open HayateComparison (loTable hiTable guardTable firstTable middleTable lastTable)
open RadixCanonicity (modulusDigit)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
open HayateLookupTables (Table lo hi guard first middle last raw lower upper guard_row
  initial interior final_pair top)

variable (xs : List K)

def Contains (t : Table) (v : List K) := ∃ i, t.row i = v

theorem lower_iff : Contains lo xs ↔ loTable xs := by
  constructor
  · rintro ⟨i,rfl⟩
    change Fin 257 at i
    rw [lower]
    split
    · rename_i h
      exact ⟨_,_,rfl,.inl ⟨⟨i.val,h⟩,rfl,rfl⟩⟩
    · exact ⟨_,_,rfl,.inr ⟨rfl,rfl⟩⟩
  rintro ⟨x,y,rfl,(⟨i,rfl,rfl⟩|⟨rfl,rfl⟩)⟩
  · exact ⟨⟨i.val,show i.val < 257 by omega⟩,(lower _).trans (ite_eq_left i.isLt)⟩
  · exact ⟨(256 : Fin 257),(lower 256).trans (ite_eq_right (by decide))⟩

theorem upper_iff : Contains hi xs ↔ hiTable xs := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,upper i,i,rfl⟩
  rintro ⟨x,rfl,i,rfl⟩
  exact ⟨i,upper i⟩

theorem guard_iff : Contains guard xs ↔ guardTable xs := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,guard_row i,i,rfl⟩
  rintro ⟨x,rfl,i,rfl⟩
  exact ⟨i,guard_row i⟩

theorem first_iff : Contains first xs ↔ firstTable xs := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,initial i⟩
  rintro ⟨i,rfl⟩
  exact ⟨i,initial i⟩

theorem middle_iff (j : ℕ) : Contains (middle j) xs ↔ middleTable j xs := by
  constructor
  · rintro ⟨i,rfl⟩
    change Fin 64 at i
    exact ⟨⟨i.val/2,by omega⟩,⟨i.val%2,by omega⟩,interior j i⟩
  rintro ⟨a,b,rfl⟩
  let i : Fin 64 := ⟨2*a.val+b.val,by omega⟩
  refine ⟨i,?_⟩
  rw [interior,show i.val/2 = a.val by dsimp [i]; omega,show i.val%2 = b.val by dsimp [i]; omega]

theorem last_iff : Contains last xs ↔ lastTable xs := by
  constructor
  · rintro ⟨i,rfl⟩
    change Fin 31 at i
    refine ⟨⟨i.val/2,by omega⟩,⟨i.val%2,by omega⟩,?_,final_pair i⟩
    rw [top]
    dsimp only
    omega
  rintro ⟨a,b,h,rfl⟩
  rw [top] at h
  let i : Fin 31 := ⟨2*a.val+b.val,by omega⟩
  refine ⟨i,?_⟩
  rw [final_pair,show i.val/2 = a.val by dsimp [i]; omega,show i.val%2 = b.val by dsimp [i]; omega]

end
end FormalProof4FHE.HasteBoots.HayateLookupEntries

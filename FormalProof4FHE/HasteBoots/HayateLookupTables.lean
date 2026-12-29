module
public import FormalProof4FHE.HasteBoots.HayateSparseSecurity

@[expose] public section
/-!
# Ordered lookup tables for the native PQ128 profile

The low byte table ends in the exceptional pair (0,1). The
last base-32 table excludes only the incoming borrow that would
overflow its top digit. The statements below identify every row
as a tuple over the extension field.
-/
namespace FormalProof4FHE.HasteBoots.HayateLookupTables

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

def raw (n : ℕ) : Raw := ⟨n % 2^64,Nat.mod_lt _ (by decide)⟩

def cast (x : Raw) := up (baseValue x)

theorem of_nat (n : ℕ) (h : n < 2^64) : cast (raw n) = (n : K) := by
  simp only [cast,raw,baseValue,Nat.mod_eq_of_lt h,map_natCast]

theorem bit (j a b : ℕ) : outgoing j a b < 2^64 := by
  unfold outgoing
  split <;> decide

structure Table where
  degree : ℕ
  columns : degree ≤ 2
  entries : ℕ
  bound : entries ≤ 1024
  words : Fin entries → Fin (degree+1) → Raw

def Table.values (t : Table) : HayateLookup.Rows K t.entries t.degree :=
  fun i j => cast (t.words i j)

def Table.row (t : Table) (i : Fin t.entries) := List.ofFn (t.values i)

def lo : Table := ⟨1,by decide,257,by decide,
  fun i => if i.val < 256 then ![raw i.val, raw 0] else ![raw 0, raw 1]⟩

def hi : Table := ⟨0,by decide,256,by decide,fun i => ![raw i.val]⟩

def guard : Table := ⟨0,by decide,1021,by decide,fun i => ![raw (i.val+1)]⟩

def first : Table := ⟨1,by decide,32,by decide,
  fun i => ![raw i.val,raw (outgoing 0 i.val 0)]⟩

def middle (j : ℕ) : Table := ⟨2,by decide,64,by decide,
  fun i => ![raw (i.val/2),raw (i.val%2),raw (outgoing j (i.val/2) (i.val%2))]⟩

def last : Table := ⟨1,by decide,31,by decide,fun i => ![raw (i.val/2),raw (i.val%2)]⟩

theorem lower (i : Fin 257) :
    lo.row i = if i.val < 256 then [(i.val : K),0] else [0,1] := by
  by_cases h : i.val < 256 <;>
    simp [Table.row,Table.values,lo,h,List.ofFn_succ,of_nat i.val (by omega),
      of_nat 0 (by decide),of_nat 1 (by decide)]

theorem upper (i : Fin 256) : hi.row i = [(i.val : K)] := by
  simp [Table.row,Table.values,hi,List.ofFn_succ,of_nat i.val (by omega)]

theorem guard_row (i : Fin 1021) : guard.row i = [((i.val+1 : ℕ) : K)] := by
  simp [Table.row,Table.values,guard,List.ofFn_succ,of_nat (i.val+1) (by omega)]

theorem initial (i : Fin 32) :
    first.row i = [(i.val : K), (outgoing 0 i.val 0 : K)] := by
  simp [Table.row,Table.values,first,List.ofFn_succ,of_nat i.val (by omega),
    of_nat _ (bit _ _ _)]

theorem interior (j : ℕ) (i : Fin 64) :
    (middle j).row i = [((i.val/2 : ℕ) : K),((i.val%2 : ℕ) : K),
      (outgoing j (i.val/2) (i.val%2) : K)] := by
  simp [Table.row,Table.values,middle,List.ofFn_succ,of_nat (i.val/2) (by omega),
    of_nat (i.val%2) (by omega),of_nat _ (bit _ _ _)]

theorem final_pair (i : Fin 31) :
    last.row i = [((i.val/2 : ℕ) : K),((i.val%2 : ℕ) : K)] := by
  simp [Table.row,Table.values,last,List.ofFn_succ,of_nat (i.val/2) (by omega),
    of_nat (i.val%2) (by omega)]

theorem top : modulusDigit p 32 12 = 15 := by decide

end
end FormalProof4FHE.HasteBoots.HayateLookupTables

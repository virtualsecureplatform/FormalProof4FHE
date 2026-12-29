module
public import FormalProof4FHE.HasteBoots.HayateLookupEntries

@[expose] public section
/-!
# Public source indices and the virtual column

One request is made for each step of the two comparisons. In
rotation the ninth request in each half checks the signed sum
of four high bytes and the borrow flag. In switching the
thirteen requests follow the base-32 limbs from low to high.
-/
namespace FormalProof4FHE.HasteBoots.HayateLookupRequests

open WhirMultiProof (Raw baseValue)
open HayateRadix (p)
open HayateBase (up)
open HayateGoldSix (K)
open HayateCandidates (Row)
open HayateLookupTables (Table lo hi guard first middle last raw)
open HayateMultiplicity (Request Plan)
open HayateBundles (Tuple)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

variable {s j r : ℕ} {I : Type}

abbrev Sources (s : ℕ) (I : Type) := Fin s → I → Row

structure Affine (s : ℕ) where
  constant : Raw
  terms : List (Raw × Fin s)
  fits : terms.length < 2^64

def Affine.value (v : Affine s) (a : Sources s I) (u : I) : Row := fun l =>
  HayateLookupTables.cast v.constant +
    (v.terms.map fun t => HayateLookupTables.cast t.1 * a t.2 u l).sum

structure Spec (s : ℕ) where
  table : Table
  slots : Fin (table.degree+1) → Fin s
  linear : Option (Affine s)
  scalar : linear.isSome → table.degree = 0

def direct (t : Table) (slots : Fin (t.degree+1) → Fin s) : Spec s :=
  ⟨t,slots,none,by simp⟩

def Spec.request (t : Spec s) (a : Sources s I) : Request I where
  degree := t.table.degree
  columns := t.table.columns
  entries := t.table.entries
  bound := t.table.bound
  table := t.table.values
  source u k :=
    match t.linear with
    | none => a (t.slots k) u
    | some v => v.value a u

def plan (spec : Fin j → Spec s) (a : Sources s I) (h : j < 2^64) : Plan I j j :=
  ⟨fun i => (spec i).request a,id,Function.surjective_id,h,h⟩

def digit (b : Fin 2) (k : Fin 8) : Fin 18 := ⟨8*b.val+k.val,by omega⟩
def flag (b : Fin 2) : Fin 18 := ⟨16+b.val,by omega⟩
def neg : Raw := raw (p-1)

def combine (b : Fin 2) : Affine 18 :=
  ⟨raw 1020,[(neg,digit b 4),(neg,digit b 5),(neg,digit b 6),(neg,digit b 7),
    (raw 1,flag b)],by simp⟩

def byHalf (b : Fin 2) (k : Fin 9) : Spec 18 :=
  if h : k.val < 4 then direct lo ![digit b ⟨k.val,by omega⟩,flag b]
  else if h : k.val < 8 then direct hi ![digit b ⟨k.val,h⟩]
  else ⟨guard,![flag b],some (combine b),by intro; rfl⟩

def main (i : Fin 18) := byHalf ⟨i.val/9,by omega⟩ ⟨i.val%9,by omega⟩

def key (i : Fin 13) : Spec 25 :=
  if i.val = 0 then direct first ![0,13]
  else if h : i.val = 12 then direct last ![12,24]
  else direct (middle i.val)
    ![⟨i.val,by omega⟩,⟨12+i.val,by omega⟩,⟨13+i.val,by omega⟩]

theorem minus_one : HayateLookupTables.cast neg = -1 := by
  have h : (p : K) = 0 := by
    rw [← map_natCast up]
    simp only [show (p : NativeFields.Goldilocks) = 0 from ZMod.natCast_self _,map_zero]
  rw [neg,HayateLookupTables.of_nat _ (by decide),Nat.cast_sub (show 1 ≤ p by decide),
    h,Nat.cast_one,zero_sub]

theorem guard_value (a : Sources 18 I) (u : I) (b : Fin 2) (l : ℕ) :
    (combine b).value a u l = 1020 - a (digit b 4) u l - a (digit b 5) u l -
      a (digit b 6) u l - a (digit b 7) u l + a (flag b) u l := by
  simp [Affine.value,combine,minus_one,HayateLookupTables.of_nat 1020 (by decide),
    HayateLookupTables.of_nat 1 (by decide)]
  ring

end
end FormalProof4FHE.HasteBoots.HayateLookupRequests

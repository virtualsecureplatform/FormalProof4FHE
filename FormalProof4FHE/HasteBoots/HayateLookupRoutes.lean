module
public import FormalProof4FHE.HasteBoots.HayateLookupSources

@[expose] public section
/-!
# Routes from physical openings to all the lookup sources

There are 54 opened rows per gate for the 18 rotation columns
and 25 per gate for switching. Each route selects a physical
address or the zero row. Agreement holds on the entire row
function, including its extension outside the logical domain.
-/
namespace FormalProof4FHE.HasteBoots.HayateLookupRoutes

open HayateLocations (Version count keyCount)
open HayateLookupSources (rotationAddr switchAddr half switching rotation switched)
open HayatePullback (Map concat)
open HayateStack (stack Layout)
open HayateLookupRequests (Sources)
open HayateBundles (Tuple)
open HayateSparse (Trace)
open WhirBatchFold (Bank)
open HayateGoldSix (K)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

def mainSlots (k : ℕ) : Fin k × Fin 18 × Fin 3 ≃ Fin (k*54) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def keySlots (k : ℕ) : Fin k × Fin 25 ≃ Fin (k*25) := finProdFinEquiv

structure Routes (s g r : ℕ) where
  addr : Fin g → Fin r
  route : Fin s → ℕ → Map g

namespace Routes
variable {s g r : ℕ} (p : Routes s g r) (d : ℕ)

def rows (u : Tuple r) : Bank K g := fun i => Trace.rows (d := d) u (p.addr i)

def read (i : Fin s) (u : Tuple r) (gate : ℕ) := concat d (p.route i gate) (p.rows d u)

def sources (l : Layout) : Sources s (Tuple r) := fun i u => stack l.split l.gates (p.read d i u)
end Routes

def main (v : Version) (k : ℕ) : Routes 18 (k*54) (count v k) where
  addr j :=
    let u := (mainSlots k).symm j
    rotationAddr v u.1 u.2.1 u.2.2
  route i gate b :=
    if g : gate < k then
      if b < 8 then
        if h : b%4 < 3 then some (mainSlots k (⟨gate,g⟩,i,⟨b%4,h⟩)) else none
      else none
    else none

def key (v : Version) (k : ℕ) : Routes 25 (k*25) (keyCount k) where
  addr j :=
    let u := (keySlots k).symm j
    switchAddr v u.1 u.2
  route i gate b :=
    if g : gate < k then
      if b = 0 then some (keySlots k (⟨gate,g⟩,i)) else none
    else none

variable (v : Version) (k e : ℕ)

theorem rot_row (i : Fin 18) (u : Tuple (count v k)) (gate : ℕ) :
    (main v k).read 18 i u gate = half v i u gate := by
  funext z
  simp only [Routes.read,main,concat,half]
  split_ifs <;>
    simp only [HayatePullback.get,Option.elim_some,Option.elim_none,Routes.rows,Equiv.symm_apply_apply] <;>
    rfl

theorem key_row (i : Fin 25) (u : Tuple (keyCount k)) (gate : ℕ) :
    (key v k).read 11 i u gate = switching v i u gate := by
  funext z
  simp only [Routes.read,key,concat,switching]
  split
  · by_cases h : z < 2^11
    · simp only [Nat.div_eq_of_lt h,ite_true,h,Nat.mod_eq_of_lt h,HayatePullback.get,Option.elim_some,Routes.rows,
        Equiv.symm_apply_apply]
    have nz : z/2^11 ≠ 0 := by omega
    rw [ite_eq_right nz,ite_eq_right h]
    rfl
  rfl

theorem rotation_sources :
    (main v k).sources 18 (HayateStack.roundOuter e) = rotation v k e := by
  funext i u
  exact congrArg (stack 10 e) (funext (rot_row v k i u))

theorem switching_sources :
    (key v k).sources 11 (HayateStack.switching e) = switched v k e := by
  funext i u
  exact congrArg (stack 11 e) (funext (key_row v k i u))

end
end FormalProof4FHE.HasteBoots.HayateLookupRoutes

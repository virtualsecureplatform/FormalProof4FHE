module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifOutput

@[expose] public section
/-! Vec reads and indexed parallel map/collect. Every success preserves
length and each output is produced by its own callback, in index order. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Orbit
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}


def data (n : ℕ) (f : ℕ → V) : Fin n → Goldilocks :=
  fun i => (value (f i)).getD 0

def valid (n : ℕ) (f : ℕ → V) := ∀ i : Fin n, (value (f i)).isSome

def readVec (n : ℕ) : V → Option (Fin n → Goldilocks)
  | .vector k f => if n = k ∧ valid n f then some (data n f) else none
  | _ => none

theorem valid_cells (f : Fin n → Goldilocks) : valid n (cells f) := by
  intro i
  rw [cells_eq]
  rfl

theorem data_cells (f : Fin n → Goldilocks) : data n (cells f) = f := by
  funext i
  rw [data,cells_eq]
  rfl

theorem readVec_eq (f : Fin n → Goldilocks) : readVec n (vec f) = some f := by
  rw [vec,readVec,ite_eq_left ⟨rfl,valid_cells f⟩,data_cells]

def indexed (n : ℕ) (f : ℕ → Option V) : V :=
  .iter n (fun i => if i < n then (f i).getD .empty else .empty) 0

def collect : V → Option V
  | .iter n f 0 => if valid n f then some (.vector n f) else none
  | _ => none

theorem indexed_eq (f : ℕ → Option V) (g : Fin n → Goldilocks)
    (ok : ∀ i : Fin n, f i = some (.custom (g i))) :
    indexed n f = .iter n (cells g) 0 := by
  unfold indexed
  congr 1
  funext i
  by_cases h : i < n
  · rw [ite_eq_left h,ok ⟨i,h⟩,cells,dite_eq_left h]
    rfl
  · simp [h,cells]

theorem collect_eq (g : Fin n → Goldilocks) :
    collect (.iter n (cells g) 0) = some (vec g) := by
  rw [collect,ite_eq_left (valid_cells g)]
  rfl

def zeroTo (v : V) : Option V :=
  match v.field 0,v.field 1 with
  | .word 0,.word n => some (.iter n Cell.word 0)
  | _,_ => none

def fft (k : ℕ) (f : ℕ → V) (n : ℕ) (g : Goldilocks) : Option V :=
  if k ≤ n ∧ valid k f then
    (Dif.transform (data k f) n g).map vec
  else none

theorem fft_eq (m : Fin d → Goldilocks) (g : Goldilocks) (le : d ≤ n)
    (domain : Dif.Supported d n g) :
    fft d (cells m) n g = some (vec (permutation m n g)) := by
  rw [fft,ite_eq_left ⟨le,valid_cells m⟩,data_cells,Dif.transform_eq m domain]
  rfl

end Orbit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

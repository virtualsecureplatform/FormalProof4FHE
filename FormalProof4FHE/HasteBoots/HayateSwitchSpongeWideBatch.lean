module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideResult

@[expose] public section
/-! Bridge to the existing uniform-length slice dispatcher.
The extracted body is run for every Rust-representable slice.
The list interface is total on unbounded mathematical lengths,
so it extends the body by the specification outside its range. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Source.Code (Entry Path Total)
namespace Sponge
variable {W : Type}

namespace Wide

open Shake (same atOr tab)

def firstLen (xs : List Bytes) := (atOr xs [] 0).length
def inputs (xs : List Bytes) : Vector Bytes := fun i => atOr xs [] i.val
def batch (k : Kernel W) (xs : List Bytes) :=
  (execute k (inputs xs)).map (fun ds => List.ofFn ds)

theorem uniform {xs : List Bytes} (n : xs.length = 8) (h : same xs = true) :
    ∀ i, (inputs xs i).length = firstLen xs := by
  intro i
  have lt : i.val < xs.length := by rw [n]; exact i.isLt
  rw [inputs,atOr,List.getElem?_eq_getElem lt,Option.getD_some]
  rw [same,List.all_eq_true] at h
  exact of_decide_eq_true (h _ (List.getElem_mem lt))

theorem batch_eq (k : Kernel W) {xs : List Bytes} (n : xs.length = 8) (h : same xs = true)
    (safe : firstLen xs+136 < 2^64) : batch k xs = some (xs.map k.hash) := by
  rw [batch,execute_eq k _ (uniform n h) safe,Option.map_some]
  have a := congrArg (List.map k.hash) (Shake.tab_atOr xs [] n)
  rw [Shake.tab_map] at a
  exact congrArg some a

def eight (k : Kernel W) (xs : List Bytes) :=
  if xs.length = 8 ∧ same xs = true ∧ firstLen xs+136 < 2^64 then
    (batch k xs).getD []
  else xs.map k.hash

theorem eight_eq (k : Kernel W) (xs : List Bytes) : eight k xs = xs.map k.hash := by
  rw [eight]
  split
  · next valid => rw [batch_eq k valid.1 valid.2.1 valid.2.2,Option.getD_some]
  · rfl

def backend (k : Kernel W) : Backend :=
  ⟨k.hash,eight k,fun xs _ => eight_eq k xs⟩

def primitive (k : Kernel W) := Shake.ofBackend (backend k)

theorem representable (k : Kernel W) (xs : List Bytes) (n : xs.length = 8)
    (h : same xs = true) (cap : firstLen xs < 2^63) :
    (primitive k).eight xs = (batch k xs).getD [] := by
  unfold primitive Shake.ofBackend backend
  exact ite_eq_left (And.intro n (And.intro h (by omega : firstLen xs+136 < 2^64)))

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeFinish
public import FormalProof4FHE.HasteBoots.HayateSwitchShrinkResult

@[expose] public section
/-! Shared bounded vector operations for finishing residuals and collecting geometric progressions. -/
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

namespace Finish
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


abbrev Pow := Power Goldilocks K
abbrev Fn := ℕ → K

inductive Data where
  | ext (x : K)
  | base (x : Goldilocks)
  | powers (us : List Pow)
  | chunks (cs : List (List Pow))

abbrev V := Cell Data
abbrev Mem := Locals Data Unit
abbrev Frame := Code.Entry Data Unit
abbrev Ans := Option (V × Mem)

def ext (x : K) : V := .custom (.ext x)
def base (x : Goldilocks) : V := .custom (.base x)
def vals (n : ℕ) (f : Fn) (i : ℕ) : V := if i < n then ext (f i) else .empty
def arr (n : ℕ) (f : Fn) : V := .vector n (vals n f)
def zeros (n : ℕ) := arr n fun _ => 0
def put (f : ℕ → V) (i : ℕ) (v : V) (j : ℕ) : V := if j = i then v else f j

def ptr (s i : ℕ) : V := .subptr s [i]

def iterate (m : Mem) (s : ℕ) : Ans := do
  let .vector n _ := m.slots s | none
  some (.iter n (ptr s) 0,m)

def update (m : Mem) (s i : ℕ) (op : K → K) : Ans := do
  let .vector n get := m.slots s | none
  if i < n then
    let .custom (.ext x) := get i | none
    some (.empty,m.write s (.vector n (put get i (ext (op x)))))
  else none

variable {s i : ℕ} {f g : Fn}

theorem arr_congr (h : ∀ j < n, f j = g j) : arr n f = arr n g := by
  unfold arr
  congr 1
  funext j
  by_cases hj : j < n <;> simp [vals,hj,show j < n → f j = g j from h j]

theorem put_eq (lt : i < n) (x : K) (eq : g i = x)
    (same : ∀ j < n, j ≠ i → g j = f j) :
    put (vals n f) i (ext x) = vals n g := by
  funext j
  by_cases h : j = i
  · subst j
    simp [put,vals,lt,eq]
  · by_cases hj : j < n
    · simp [put,vals,h,hj,same j hj h]
    · simp [put,vals,h,hj]

theorem update_eq (m : Mem) (dst : m.slots s = arr n f) (lt : i < n) (op : K → K)
    (eq : g i = op (f i)) (same : ∀ j < n, j ≠ i → g j = f j) :
    update m s i op = some (.empty,m.write s (arr n g)) := by
  rw [update,dst,arr]
  dsimp only
  rw [ite_eq_left lt,show vals n f i = ext (f i) from ite_eq_left lt]
  dsimp only [ext]
  rw [show put (vals n f) i (.custom (.ext (op (f i)))) = vals n g from put_eq lt _ eq same]
  rfl

theorem store_eq (lt : i < n) (x : K) (eq : g i = x)
    (same : ∀ j < n, j ≠ i → g j = f j) :
    (arr n f).replace [i] (ext x) = arr n g := by
  rw [arr,Cell.replace,ite_eq_left lt]
  exact congrArg (Cell.vector n) (put_eq lt _ eq same)

def powerAt (xs : List Pow) (i : ℕ) : V :=
  let u := xs[i]?.getD ⟨0,0⟩
  .pair (base u.x) (ext u.scale)

def powerList (xs : List Pow) : V := .custom (.powers xs)

def geo (xs : List Pow) (j : ℕ) : K := (xs.map (fun u => u.value j)).sum

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

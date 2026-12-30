module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameModel

@[expose] public section
/-! Interpret equality vectors by their generating point. The dot
product takes its length from the right operand, so the target and
terminal table bounds appear explicitly in the refinement equations.
The polynomial helper consumes the two entries in transmitted order. -/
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

namespace Model
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


def rowFrom (xs : List K) : Atom a :=
  .rows xs.length (Rust.takeN xs.length 0 xs)

theorem rowFrom_eq (γ : Fin d → K) :
    rowFrom (a := a) (List.ofFn γ) = .rows d γ := by
  rw [rowFrom,List.length_ofFn,take_ofFn]

def dotRows (γ : Fin d → K) (xs : List K) : K :=
  dot (fun i : Fin xs.length => eqWeight γ (bits i)) (Rust.takeN xs.length 0 xs)

theorem dotRows_eq (γ : Fin d → K) (xs : List Sextic) (len : xs.length = n) :
    dotRows γ (xs.map value) =
      dot (fun i : Fin n => eqWeight γ (bits i)) (Rust.elems n xs) := by
  rw [dotRows,List.length_map,len]
  rfl

theorem dotTargets (γ : Fin d → K) (xs : List Sextic) (len : xs.length = 2^d) :
    dotRows γ (xs.map value) = Rust.firstValue γ xs :=
  dotRows_eq _ _ len

theorem dotPoint (γ : Fin (P a j).m → K) (xs : List Sextic) (len : xs.length = (P a j).k) :
    dotRows γ (xs.map value) = View.atPoint (p := P a j) γ (Rust.elems (P a j).k xs) :=
  dotRows_eq _ _ len

def dotExt (v x : Slot a) : Option (Slot a) :=
  match v with
  | .custom (.rows _ γ) => some (scalar (dotRows γ (elements x)))
  | .custom (.weights n w) => some (scalar (dot w (Rust.takeN n 0 (elements x))))
  | _ => none

def initResidual (j : Fin 6) (x : Slot a) : Slot a :=
  .custom (.residual j (Residual.start Goldilocks (Rust.takeN (P a j).k 0 (elements x))))

def finishResidual (x : Slot a) : Option (Slot a) :=
  match x with
  | .custom (.residual j r) => some (.custom (.weights (P a j).k r.finish))
  | _ => none

def advance (v : K) (p : List K) (z : K) : Option K :=
  match p with
  | [c,quad] => some (c + z * ((v - c - c - quad) + z * quad))
  | _ => none

def compareValues (x y : Slot a) : Option (Slot a) :=
  match x,y with
  | .custom (.scalar x),.custom (.scalar y) => some (.flag (decide (x ≠ y)))
  | _,_ => none

theorem compare_false {x y : K}
    (eq : compareValues (scalar (a := a) x) (scalar y) = some (.flag false)) : x = y := by
  change some (Cell.flag (X := Atom a) (decide (x ≠ y))) = some (.flag false) at eq
  simpa using eq

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

module
public import FormalProof4FHE.HasteBoots.HayateSwitchCheckedDot
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameModel

@[expose] public section
/-! Interpret equality vectors by their generating point. Check
the actual right operand length before invoking the extracted dot
product. All six stage shapes fit the two dispatch branches.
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
  let xs := elements x
  match v with
  | .custom (.rows d γ) =>
    if xs.length = 2^d then
      (Arithmetic.checkedDot (fun i : Fin xs.length => eqWeight γ (bits i))
        (Rust.takeN xs.length 0 xs)).map scalar
    else none
  | .custom (.weights n w) =>
    if xs.length = n then (Arithmetic.checkedDot w (Rust.takeN n 0 xs)).map scalar
    else none
  | _ => none

theorem table_shape (a : Setup) (j : Fin 6) :
    (P a j).k = 2^(P a j).m ∧ (P a j).k ≤ 2^63 := by
  simp only [P,plan]
  fin_cases j <;> decide +kernel

theorem dotRows_run (γ : Fin d → K) (x : Slot a)
    (len : (elements x).length = 2^d) (fit : (elements x).length ≤ 2^63) :
    dotExt (.custom (.rows d γ)) x = some (scalar (dotRows γ (elements x))) := by
  change (if (elements x).length = 2^d then _ else none) = _
  rw [ite_eq_left len,Arithmetic.checkedDot_eq fit,Option.map_some]
  rfl

theorem dotWeights_run (w : Fin n → K) (x : Slot a)
    (len : (elements x).length = n) (fit : n ≤ 2^63) :
    dotExt (.custom (.weights n w)) x =
      some (scalar (dot w (Rust.takeN n 0 (elements x)))) := by
  change (if (elements x).length = n then _ else none) = _
  rw [ite_eq_left len,Arithmetic.checkedDot_eq fit,Option.map_some]

theorem targets_run (γ : Fin (P a j).d → K) (xs : List Sextic) (len : xs.length = 2^(P a j).d) :
    dotExt (.custom (.rows _ γ)) (fields (a := a) xs).cell =
      some (scalar (Rust.firstValue γ xs)) := by
  have size : (elements (fields (a := a) xs).cell).length = 2^(P a j).d := by
    rw [elements_fields,List.length_map,len]
  have fit : 2^(P a j).d ≤ (2:ℕ)^63 := by
    simp only [P,plan]
    fin_cases j <;> decide +kernel
  rw [dotRows_run _ _ size (size.le.trans fit),elements_fields,dotTargets _ _ len]

theorem point_run (γ : Fin (P a j).m → K) (xs : List Sextic) (len : xs.length = (P a j).k) :
    dotExt (.custom (.rows _ γ)) (fields (a := a) xs).cell =
      some (scalar (View.atPoint (p := P a j) γ (Rust.elems (P a j).k xs))) := by
  have size : (elements (fields (a := a) xs).cell).length = (P a j).k := by
    rw [elements_fields,List.length_map,len]
  obtain ⟨width,fit⟩ := table_shape a j
  rw [dotRows_run _ _ (size.trans width) (size.le.trans fit),elements_fields,dotPoint _ _ len]

theorem weight_run (w : Fin (P a j).k → K) (xs : List Sextic) (len : xs.length = (P a j).k) :
    dotExt (.custom (.weights _ w)) (fields (a := a) xs).cell =
      some (scalar (dot w (Rust.elems (P a j).k xs))) := by
  have size : (elements (fields (a := a) xs).cell).length = (P a j).k := by
    rw [elements_fields,List.length_map,len]
  rw [dotWeights_run _ _ size (table_shape a j).2,elements_fields]
  rfl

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

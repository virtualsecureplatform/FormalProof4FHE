module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsValue

@[expose] public section
/-! Run field_to_array, including its from_fn callback and the
assignment to coefficient zero. The proof checks all six results
before exposing a total row. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open NativeFieldRepresentation NativeFields NativeGoldArithmetic

namespace Words

def filler (cap : V) (i : Fin 6) :=
  let vm := machine fun id xs =>
    match id,xs with
    | 198,[] => Code.evaluate plain Code.goldZero 1 []
    | _,_ => none
  Code.evaluate vm Code.goldFill 2 [cap,.pair (.word i.val) .empty]

def arrayVM := machine fun id xs =>
  match id,xs with
  | 319,[cap] => do
    let cells ← (List.finRange 6).mapM (filler cap)
    pure (.vector 6 fun j => cells[j]?.getD .empty)
  | _,_ => none

def array (x : GoldWord) := Code.evaluate arrayVM Code.goldArray 3 [field x]

def coeff (x : GoldWord) (j : Fin 6) := if j = 0 then x else 0

theorem lane (x : GoldWord) (j : Fin 6) :
    (array x).bind (fun v => read (v.part j.val)) = some (coeff x j) := by
  fin_cases j
  · exact congrArg some (word_val x)
  all_goals rfl

def row (x : GoldWord) (i : Fin 6) :=
  ((array x).bind fun v => read (v.part i.val)).getD 0

theorem row_eq (x : GoldWord) : row x = coeff x := by
  funext j
  rw [row,lane]
  rfl

end Words
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

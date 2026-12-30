module
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffOps
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeRun
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeLinear
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameLinear

@[expose] public section
/-! Execute the extracted polynomial step and residual constructor.
Both products pass through the extracted binomial extension
multiplication. Direct field addition, subtraction and the empty vector
constructors are the remaining operations interpreted here. -/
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

namespace Linked
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model

def arithmeticWith (op : Arithmetic.Coeff.Ops) (id : ℕ) (xs : List (Slot a)) : Option (Slot a) :=
  match id,xs with
  | 74,[] => some (scalar op.one)
  | 80,[.custom (.scalar x),.custom (.scalar y)] => some (scalar (op.mul x y))
  | 136,[.custom (.scalar x),.custom (.scalar y)] => some (scalar (op.add x y))
  | 162,[.custom (.scalar x),.custom (.scalar y)] => some (scalar (op.sub x y))
  | 83,[] | 84,[] => some Slice.zero.cell
  | _,_ => none

def arithmetic : ℕ → List (Slot a) → Option (Slot a) :=
  arithmeticWith Arithmetic.Coeff.source

def nextTerm (v c quad z : K) : Option (Slot a) :=
  Code.evaluate (Code.plain arithmetic) Code.nextValue 8
    [scalar v,(vector [c,quad]).cell,scalar z]

theorem nextTerm_eq (v c quad z : K) :
    nextTerm (a := a) v c quad z =
      some (scalar (c + z * ((v - c - c - quad) + z * quad))) := by
  rw [nextTerm,arithmetic,Arithmetic.Coeff.source_eq]
  rfl

def advance (v : K) (p : List K) (z : K) : Option (Slot a) :=
  match p with
  | [c,q] => nextTerm v c q z
  | _ => none

theorem advance_eq (v : K) (p : List K) (z : K) :
    advance (a := a) v p z = (Model.advance v p z).map scalar := by
  match p with
  | [] | [_] | _::_::_::_ => rfl
  | [c,q] =>
    change nextTerm v c q z = _
    rw [nextTerm_eq]
    rfl

def residualResult (a : Setup) (j : Fin 6) (raw : Slot a) : Option (Slot a) := do
  let .data 0 borrowed := raw.field 0 | none
  let .custom (.scalar scale) := raw.field 1 | none
  let .vector 0 _ := raw.field 2 | none
  let .vector 0 _ := raw.field 3 | none
  let w := Rust.takeN (P a j).k 0 (elements (borrowed 0))
  pure (.custom (.residual j ⟨w,scale,[],[]⟩))

def initialResidual (j : Fin 6) (x : Slot a) : Option (Slot a) :=
  (Code.evaluate (Code.plain arithmetic) Code.initialResidual 4
    [(vector (elements x)).cell]).bind (residualResult a j)

theorem initialResidual_eq (j : Fin 6) (x : Slot a) :
    initialResidual j x = some (initResidual j x) := by
  rw [initialResidual,arithmetic,Arithmetic.Coeff.source_eq]
  change some (.custom (.residual j ⟨Rust.takeN (P a j).k 0
    (elements (vector (a := a) (elements x)).cell),1,[],[]⟩) : Slot a) = _
  rw [elements_vector]
  rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

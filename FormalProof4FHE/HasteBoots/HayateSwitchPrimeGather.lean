module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeMultiply
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeGather

@[expose] public section
/-! Register shapes for the two small butterfly widths. The
128-to-256 cast leaves the high half unspecified. The insert replaces
it without ever reading it. All shuffle immediates are checked on the
corresponding monomorphized intrinsic. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

def four {A : Type} (a b c d : A) (i : Fin 4) : A :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def two (a b : V) : V := .vector 2 fun i => if i = 0 then a else if i = 1 then b else .empty

theorem eta4 {A : Type} (x : Fin 4 → A) :
    four (x 0) (x 1) (x 2) (x 3) = x := by
  funext i
  fin_cases i <;> rfl

namespace Gather

def left2 {A : Type} (x y : Fin 4 → A) := four (x 0) (x 1) (y 0) (y 1)
def right2 {A : Type} (x y : Fin 4 → A) := four (x 2) (x 3) (y 2) (y 3)
def left1 {A : Type} (x y : Fin 4 → A) := four (x 0) (y 0) (x 2) (y 2)
def right1 {A : Type} (x y : Fin 4 → A) := four (x 1) (y 1) (x 3) (y 3)
def swap12 {A : Type} (x : Fin 4 → A) := four (x 0) (x 2) (x 1) (x 3)

def arr (x : Quad) : V := .vector 4 fun i => .word (x (Fin.ofNat 4 i))

def words (a b c d : V) : Option V :=
  match a,b,c,d with
  | .word w,.word x,.word y,.word z => some (reg (four w x y z))
  | _,_,_,_ => none

def action : Action
  | 680,[s] => refOp 680 [s]
  | 837,[v] | 845,[v] | 985,[_,v] | 987,[_,v] => some v
  | 977,[_,.word x] => some (.pair (.word x) (.word x))
  | 978,[_,v] => some (.pair v .empty)
  | 979,[_,x,y] => words ((x.field 0).field 0) ((x.field 0).field 1) (y.field 0) (y.field 1)
  | 980,[_,.custom (.quad x),.custom (.quad y)] => some (reg (left2 x y))
  | 981,[_,.custom (.quad x),.custom (.quad y)] => some (reg (right2 x y))
  | 982,[v] => words (v.part 0) (v.part 1) (v.part 2) (v.part 3)
  | 983,[_,.custom (.quad x),_] => some (reg (left2 x x))
  | 984,[_,_,.custom (.quad y)] => some (reg (right2 y y))
  | 986,[_,.custom (.quad x),.custom (.quad y)] => some (reg (four (x 0) (y 0) (x 3) (y 3)))
  | 988,[_,.custom (.quad x),.custom (.quad y)] => some (reg (left1 x y))
  | 989,[_,.custom (.quad x),.custom (.quad y)] => some (reg (right1 x y))
  | _,_ => none

def permute2 (x y : ℕ) :=
  Code.evaluate (plain action) Code.permute2 11 [token,two (.word x) (.word y)]

def permute1 (x : Quad) := Code.evaluate (plain action) Code.permute1 10 [token,arr x]

def shuffle (p : Body) (x y : Quad) :=
  (Code.evaluate (plain action) p 14 [token,two (reg x) (reg y)]).map fun v =>
    two (v.part 0) (v.part 1)

theorem permute2_eq (x y : ℕ) : permute2 x y = some (reg (four x x y y)) := rfl

theorem permute1_eq (x : Quad) : permute1 x = some (reg (swap12 x)) := rfl

theorem interleave2_eq (x y : Quad) :
    shuffle Code.interleave2 x y = some (two (reg (left2 x y)) (reg (right2 x y))) := rfl

theorem interleave1_eq (x y : Quad) :
    shuffle Code.interleave1 x y = some (two (reg (left1 x y)) (reg (right1 x y))) := rfl

end Gather

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

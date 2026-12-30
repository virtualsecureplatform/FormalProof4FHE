module
public import FormalProof4FHE.HasteBoots.HayateSwitchWideBuffer
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeDotScalar

@[expose] public section
/-! Sum of two tile outputs. The from_fn adapter checks the six
extracted closure applications in coordinate order. The add service
uses lazy-word addition on the supplied raw limbs. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

def addRow (a b : Sextic) : Sextic := fun i => add (a i) (b i)

theorem addRow_value (a b : Sextic) :
    value (addRow a b) = value a + value b := by
  apply HayateGoldSix.basis.equivFun.injective
  unfold value
  rw [map_add]
  simp only [LinearEquiv.apply_symm_apply]
  funext i
  exact add_value _ _

def plusGold (op : Words.Ops) (id : ℕ) (xs : List V) : Option V := do
  let (208,[a,b]) := (id,xs) | none
  let .word x := a.field 0 | none
  let .word y := b.field 0 | none
  pure (gold (op.binary .plus (trunc x) (trunc y)).val)

def entry (f : V) (i : Fin 6) :=
  Code.evaluate (Code.plain (plusGold Words.source)) Code.goldSumLane 4 [f,.pair (.word i.val) .empty]

def collect (f : Fin 6 → Option V) : Option V :=
  if ∀ i, (f i).isSome then some (array fun i => (f i).getD .empty) else none

def generate (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 491,[f] => collect (entry f)
  | _,_ => none

def sumRows (x y : V) : Option V :=
  Code.evaluate (Code.plain generate) Code.goldSum 2 [x,y]

def closure (x y : V) :=
  ((Code.before (Code.plain generate) Code.goldSum 0 [x,y] ()).slots 3)

theorem entry_run (a b : Sextic) (i : Fin 6) :
    entry (closure (row a) (row b)) i = some (gold (addRow a b i).val) := by
  have raw (w : GoldWord) : trunc w.val = w := Fin.ext (Nat.mod_eq_of_lt w.isLt)
  change entry _ i = some (gold (add (a i) (b i)).val)
  rw [← raw (a i),← raw (b i),entry,Words.source_eq]
  fin_cases i <;> rfl

theorem collect_eq (a : Sextic) :
    collect (fun i => some (gold (a i).val)) = some (row a) := by
  rw [collect,ite_eq_left (by intro; rfl)]
  rfl

theorem sumRows_run (a b : Sextic) :
    sumRows (row a) (row b) = some (row (addRow a b)) := by
  let vm := Code.plain generate
  let xs := [row a,row b]
  let m := Code.before vm Code.goldSum 0 xs ()
  have first : Code.invoke vm Code.goldSum 1 xs () = Code.resume 0 2
      ((collect (entry (closure (row a) (row b)))).map (·,m)) := by rfl
  rw [funext (entry_run a b),collect_eq] at first
  rw [sumRows,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 1,first]
  rfl

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

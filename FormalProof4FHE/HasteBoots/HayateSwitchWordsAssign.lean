module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsBinary
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeGoldField

@[expose] public section
/-! Check both levels of assignment. The outer body passes a
mutable reference to the word in Goldilocks. The inner one writes
the result of the reduction back to that word. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open NativeFieldRepresentation NativeFields NativeGoldArithmetic

namespace Words

def assignBody : Op → Body
  | .plus => Code.wordAddAssign
  | .minus => Code.wordSubAssign
  | .times => Code.wordMulAssign

def assign (op : Op) (x y : GoldWord) : Option V := do
  let p := assignBody op
  let (_,out,_) ← Code.mutate (machine calls) p 1
    [Code.borrow p,.word y.val,.absent] (.word x.val) ()
  pure out

theorem assign_eq (op : Op) (x y : GoldWord) :
    assign op x y = some (.word (op.spec x y).val) := by
  unfold assign
  rw [calls_eq]
  conv => rhs; rw [← word_val x,← word_val y]
  cases op <;> rfl

def field (x : GoldWord) : V := .pair (.word x.val) .empty

def read (v : V) : Option GoldWord :=
  match v.field 0 with
  | .word n => some (word n)
  | _ => none

def binaryBody : Op → Body
  | .plus => Code.goldPlus
  | .minus => Code.goldSub
  | .times => Code.goldMul

def binary (op : Op) (x y : GoldWord) : Option GoldWord :=
  (Code.evaluate (machine calls) (binaryBody op) 2 [field x,field y]).bind read

theorem binary_eq (op : Op) (x y : GoldWord) :
    binary op x y = some (op.spec x y) := by
  rw [binary,calls_eq]
  have run (o : Op) :
      (Code.evaluate (machine spec) (binaryBody o) 2 [field x,field y]).bind read =
      some (word (o.spec (word x.val) (word y.val)).val) := by cases o <;> rfl
  rw [run,word_val,word_val,word_val]

abbrev Assign := Op → GoldWord → GoldWord → Option V

def update (f : Assign) (o : Op) (m : Locals Unit Unit) (a : V) (y : ℕ) : Option (V × Locals Unit Unit) := do
  let .word x := a.deref m.slots | none
  let z ← f o (word x) (word y)
  pure (.empty,{m with slots := m.slots.store a z})

def assignVM (f : Assign) : VM := ⟨globals,fun id xs m =>
  match id,xs with
  | 328,[a,.word y,.data 0 _] => update f .plus m a y
  | 408,[a,.word y,.data 0 _] => update f .minus m a y
  | 286,[a,.word y,.data 0 _] => update f .times m a y
  | _,_ => none⟩

def writeBody : Op → Body
  | .plus => Code.goldAddAssign
  | .minus => Code.goldSubAssign
  | .times => Code.goldMulAssign

def write (op : Op) (x y : GoldWord) : Option GoldWord := do
  let p := writeBody op
  let (_,out,_) ← Code.mutate (assignVM assign) p 1
    [Code.borrow p,field y] (field x) ()
  read out

theorem write_eq (op : Op) (x y : GoldWord) :
    write op x y = some (op.spec x y) := by
  have he : assign = fun o u v => some (.word (o.spec u v).val) :=
    funext fun o => funext fun u => funext (assign_eq o u)
  unfold write
  rw [he]
  conv => rhs; rw [← word_val x,← word_val y,← word_val (op.spec _ _)]
  cases op <;> rfl

end Words
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

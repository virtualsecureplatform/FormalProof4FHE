module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsAssign
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeGoldCast

@[expose] public section
/-! Construction preserves a lazy word, but value and equality
inspect its canonical representative. Both canonicalization bodies
perform at most one subtraction. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open NativeFieldRepresentation NativeFields NativeGoldArithmetic

namespace Words

def new (n : ℕ) := (Code.evaluate plain Code.goldNew 1 [.word n]).bind read
def zero := (Code.evaluate plain Code.goldZero 1 []).bind read
def one := (Code.evaluate plain Code.goldOne 1 []).bind read

theorem new_eq (n : ℕ) : new n = some (word n) := by rfl
theorem zero_eq : zero = some 0 := by rfl
theorem one_eq : one = some 1 := by rfl

def input (borrow : Bool) (x : GoldWord) : List V :=
  if borrow then [field x] else [.word x.val]

def cf (borrow : Bool) := if borrow then Code.goldView else Code.goldCanon

def canon (borrow : Bool) (x : GoldWord) :=
  Code.evaluate plain (cf borrow) 3 (input borrow x)

theorem canon_eq (b : Bool) (x : GoldWord) : canon b x = some (.word (goldCanonical x)) := by
  let m := Code.before plain (cf b) 0 (input b x) ()
  have step : Code.invoke plain (cf b) 1 (input b x) () =
      .atBlock (if decide (goldilocksModulus ≤ x.val) then 1 else 2) m := by
    cases b <;> rfl
  have ret : Code.invoke plain (cf b) 3 (input b x) () =
      .returned (.word (goldCanonical x)) () := by
    rw [show 3 = 1+2 from rfl,Code.invoke_add,step]
    by_cases h : goldilocksModulus ≤ x.val
    · have hx : x.val - goldilocksModulus < 2^64 := lt_of_le_of_lt (Nat.sub_le _ _) x.isLt
      simp only [h,decide_true,ite_true,goldCanonical]
      have eq : (x.val + wordModulus - goldilocksModulus) % wordModulus =
          x.val - goldilocksModulus := by
        unfold wordModulus
        omega
      rw [← eq]
      cases b <;> rfl
    · simp only [h,decide_false,Bool.false_eq_true,ite_false,goldCanonical]
      cases b <;> rfl
  unfold canon Code.evaluate
  rw [Code.eval_iff.mpr ret]
  rfl

def convert (f : Bool → GoldWord → Option V) : VM := machine fun id xs =>
  match id,xs with
  | 311,[.word n] => f false (word n)
  | 485,[x] => (read x).bind (f true)
  | _,_ => none

def value (x : GoldWord) := Code.evaluate (convert canon) Code.goldValue 2 [field x]

def equal (x y : GoldWord) :=
  Code.evaluate (convert canon) Code.goldEqual 3 [field x,field y]

theorem convert_eq :
    convert canon = convert (fun _ x => some (.word (goldCanonical x))) :=
  congrArg convert (funext fun b => funext (canon_eq b))

theorem value_eq (x : GoldWord) : value x = some (.word (goldCanonical x)) := by
  rw [value,convert_eq]
  change some (Cell.word (goldCanonical (word x.val))) = _
  rw [word_val]

theorem equal_eq (x y : GoldWord) :
    equal x y = some (.flag (decide (goldValue x = goldValue y))) := by
  rw [equal,convert_eq]
  change some (Cell.flag (decide (goldCanonical (word x.val) = goldCanonical (word y.val)))) = _
  rw [word_val,word_val,← goldValue_val,← goldValue_val]
  simp only [Option.some.injEq,Cell.flag.injEq,decide_eq_decide]
  constructor
  · intro e
    exact ZMod.val_injective _ e
  · exact congrArg ZMod.val

end Words
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

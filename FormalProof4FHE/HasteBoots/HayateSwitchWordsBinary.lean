module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsReduce
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsSub

@[expose] public section
/-! Each native word operation returns the exact lazy representative
used by the arithmetic proofs. A product of two u64 values fits in u128. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open NativeFieldRepresentation NativeFields NativeGoldArithmetic

namespace Words

def mulVM : VM := machine fun id xs =>
  match id,xs with
  | 445,[.wide n] => reduceRun n
  | _,_ => none

theorem mul_word (x y : GoldWord) :
    Code.evaluate mulVM Code.wordMul 2 (args x.val y.val) = some (.word (mul x y).val) := by
  have exactProduct : (x.val * y.val) % 2^128 = (mulWide x y).val :=
    Nat.mod_eq_of_lt (mulWide x y).isLt
  let m := Code.before mulVM Code.wordMul 0 (args x.val y.val) ()
  have ret : Code.invoke mulVM Code.wordMul 2 (args x.val y.val) () =
      .returned (.word (mul x y).val) () := by
    change mulVM.run Code.wordMul (Code.resume 0 2
      ((reduceRun ((x.val*y.val) % 2^128)).map (·,m))) 1 = _
    rw [exactProduct,reduce_eq]
    rfl
  unfold Code.evaluate
  rw [Code.eval_iff.mpr ret]
  rfl

inductive Op where
  | plus
  | minus
  | times

def Op.spec : Op → GoldWord → GoldWord → GoldWord
  | .plus => add
  | .minus => sub
  | .times => mul

def bin (op : Op) (x y : GoldWord) :=
  let xs := args x.val y.val
  match op with
  | .plus => Code.evaluate (machine overflow) Code.wordAdd 5 xs
  | .minus => Code.evaluate (machine overflow) Code.wordSub 5 xs
  | .times => Code.evaluate mulVM Code.wordMul 2 xs

theorem bin_eq (op : Op) (x y : GoldWord) :
    bin op x y = some (.word (op.spec x y).val) := by
  cases op
  · rw [bin,add_word,add_eq]; rfl
  · rw [bin,sub_word,sub_eq]; rfl
  · exact mul_word _ _

def word (n : ℕ) : GoldWord := ⟨n % 2^64,Nat.mod_lt _ (by decide)⟩

theorem word_val (x : GoldWord) : word x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

def wide (n : ℕ) : WideWord := ⟨n % 2^128,Nat.mod_lt _ (by decide)⟩

def dispatch (f : Op → GoldWord → GoldWord → Option V) (r : WideWord → Option V) : Fn
  | 327,[.word x,.word y,.data 0 _] => f .plus (word x) (word y)
  | 283,[.word x,.word y,.data 0 _] => f .minus (word x) (word y)
  | 326,[.word x,.word y,.data 0 _] => f .times (word x) (word y)
  | 445,[.wide x] => r (wide x)
  | _,_ => none

def calls := dispatch bin (fun x => reduceRun x.val)
def spec := dispatch (fun op x y => some (.word (op.spec x y).val))
    (fun x => some (.word (reduce x).val))

theorem calls_eq : calls = spec := by
  exact congrArg₂ dispatch (funext fun op => funext fun x => funext (bin_eq op x))
    (funext reduce_eq)

def long (lo hi : ℕ) := Code.evaluate (machine calls) Code.goldLong 3 [.wide lo,.word hi]

theorem long_eq (lo hi : ℕ) :
    long lo hi = some (.word (sub (reduce (wide lo)) (word (hi <<< 32))).val) := by
  rw [long,calls_eq]
  let z := reduce (wide lo)
  change some (Cell.word (sub (word z.val) (word ((hi <<< (32%64)) % 2^64))).val) = _
  rw [word_val z,show word ((hi <<< (32%64)) % 2^64) = word (hi <<< 32) from
    word_val (word (hi <<< 32))]

end Words
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

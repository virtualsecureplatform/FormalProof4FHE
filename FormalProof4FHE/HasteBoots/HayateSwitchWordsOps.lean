module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsArray

@[expose] public section
/-! Bundle the native Goldilocks operations used by release callers.
All options are proved successful. These projections provide total
functions for the service tables without losing the exact words. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open NativeFieldRepresentation NativeFields NativeGoldArithmetic

namespace Words

def number : V → Option ℕ
  | .word n => some n
  | _ => none

def flag : V → Option Bool
  | .flag b => some b
  | _ => none

def make (n : ℕ) := ((Code.evaluate plain Code.goldNew 1 [.word n]).bind fun v =>
  number (v.field 0)).getD 0

theorem make_eq (n : ℕ) : make n = n := by rfl

structure Ops where
  zero : GoldWord
  one : GoldWord
  new : ℕ → GoldWord
  value : GoldWord → ℕ
  equal : GoldWord → GoldWord → Bool
  row : GoldWord → Fin 6 → GoldWord
  binary : Op → GoldWord → GoldWord → GoldWord
  write : Op → GoldWord → GoldWord → GoldWord
  wide : WideWord → GoldWord
  subReduce : GoldWord → GoldWord → GoldWord

def source : Ops :=
  ⟨zero.getD 0,one.getD 0,fun x => (new x).getD 0,
   fun x => ((value x).bind number).getD 0,
   fun x y => ((equal x y).bind flag).getD false,row,
   fun o x y => (binary o x y).getD 0,fun o x y => (write o x y).getD 0,
   fun x => word (((reduceRun x.val).bind number).getD 0),
   fun x y => word (((bin .minus x y).bind number).getD 0)⟩

def model : Ops :=
  ⟨0,1,word,goldCanonical,fun x y => decide (goldValue x = goldValue y),
   coeff,Op.spec,Op.spec,reduce,sub⟩

theorem get_word (v : Option V) (x : GoldWord) (h : v = some (.word x.val)) :
    word ((v.bind number).getD 0) = x := by
  rw [h]
  exact word_val x

theorem get_number (v : Option V) (n : ℕ) (h : v = some (.word n)) :
    (v.bind number).getD 0 = n := by rw [h]; rfl

theorem get_flag (v : Option V) (b : Bool) (h : v = some (.flag b)) :
    (v.bind flag).getD false = b := by rw [h]; rfl

theorem source_eq : source = model := by
  rw [source,model,Ops.mk.injEq]
  refine ⟨rfl,rfl,rfl,?_,?_,funext row_eq,?_,?_,?_,?_⟩
  · exact funext fun x => get_number _ _ (value_eq x)
  · exact funext fun x => funext fun y => get_flag _ _ (equal_eq x y)
  · funext op x y
    rw [binary_eq]
    rfl
  · funext op x y
    rw [write_eq]
    rfl
  · exact funext fun x => get_word _ _ (reduce_eq x)
  · exact funext fun x => funext fun y => get_word _ (sub x y) (bin_eq .minus x y)

end Words
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

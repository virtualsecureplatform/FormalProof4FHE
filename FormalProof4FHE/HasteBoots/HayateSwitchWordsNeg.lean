module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsField
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePlanNeg

@[expose] public section
/-! The setup extraction uses the canonical Goldilocks negation.
Its zero branch also handles a lazy word equal to the modulus. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024


open NativeFieldRepresentation NativeFields NativeGoldArithmetic

namespace Words


def negVM (f : GoldWord → Option V) : VM :=
  ⟨fun i => if i = 47 then .word goldilocksModulus else .empty,
    fun id xs m => match id,xs with
      | 111,[.word n] => (f (word n)).map (·,m)
      | _,_ => none⟩

def wordNeg (x : GoldWord) :=
  Code.evaluate (negVM (canon false)) Code.wordNeg 3 [.word x.val,.absent]

theorem wordNeg_eq (x : GoldWord) :
    wordNeg x = some (.word (neg x).val) := by
  let vm := negVM (canon false)
  let xs : List V := [.word x.val,.absent]
  let m := Code.before vm Code.wordNeg 0 xs ()
  have first : Code.invoke vm Code.wordNeg 1 xs () =
      Code.resume 3 2 ((canon false (word x.val)).map (·,m)) := rfl
  rw [word_val,canon_eq] at first
  let next := Progress.atBlock 2 (m.write 3 (.word (goldCanonical x)))
  let frame := m.write 3 (.word (goldCanonical x))
  let b := {frame with slots := Bank.update vm.globals frame.slots Code.wordNeg.blocks[1].body}
  have ret : Code.invoke vm Code.wordNeg 3 xs () =
      .returned (.word (negRaw x)) () := by
    rw [show 3 = 1+2 from rfl,Code.invoke_add,first]
    have step : vm.run Code.wordNeg next 1 =
        .atBlock (if decide (goldCanonical x = 0) then 3 else 4) b := by rfl
    change vm.run Code.wordNeg next 2 = _
    rw [show 2 = 1+1 from rfl,Machine.run_add,step,negRaw]
    by_cases h : goldCanonical x = 0
    · rw [decide_eq_true h,ite_eq_left rfl,ite_eq_left h]
      rfl
    · have lt := goldCanonical_lt x
      have eq : (goldilocksModulus + wordModulus - goldCanonical x) % wordModulus =
          goldilocksModulus - goldCanonical x := by
        unfold wordModulus goldilocksModulus at *
        omega
      rw [decide_eq_false h,ite_eq_right Bool.false_ne_true,ite_eq_right h,← eq]
      rfl
  unfold wordNeg Code.evaluate
  rw [Code.eval_iff.mpr ret]
  rfl

def negCall (f : GoldWord → Option V) := machine fun id xs =>
  match id,xs with
  | 233,[.word n,.data 0 _] => f (word n)
  | _,_ => none

def goldNeg (x : GoldWord) :=
  (Code.evaluate (negCall wordNeg) Code.goldNeg 2 [field x]).bind read

theorem goldNeg_eq (x : GoldWord) : goldNeg x = some (neg x) := by
  rw [goldNeg,show wordNeg = _ from funext wordNeg_eq]
  change some (word (neg (word x.val)).val) = _
  rw [word_val,word_val]

def fieldNeg (x : Goldilocks) := goldValue ((goldNeg (Wire.gold x)).getD 0)

theorem fieldNeg_eq : fieldNeg = fun x => -x := by
  funext x
  rw [fieldNeg,goldNeg_eq,Option.getD_some,neg_value]
  exact congrArg Neg.neg (Wire.gold_eq x)

end Words
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

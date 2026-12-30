module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeDepth
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeFeature

@[expose] public section
/-! Follow the CPU feature test and the option constructor.
Both outcomes remain possible throughout the forward proof. -/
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

namespace Plan

/-- The external CPU test is a parameter. Each unchecked zero-sized
feature token is available only after the positive feature test. -/
def cpu (available : Bool) : Action
  | 645,[] => some (.flag available)
  | 646,[] | 647,[] | 648,[] | 649,[] | 650,[]
  | 651,[] | 652,[] | 653,[] | 654,[] | 655,[]
  | 656,[] | 657,[] | 658,[] | 659,[] =>
    if available then some .empty else none
  | _,_ => none

def probe (available : Bool) := Code.evaluate (plain (cpu available)) Code.v3Try 17 []

def package := Code.evaluate (plain (fun _ _ => none)) Code.makeV3 1 [.empty]

theorem package_eq : package = some token := by
  refine congrArg some (congrArg (Cell.data (X := Data) 0) ?_)
  funext i
  rcases i with _|_|i <;> rfl

/-- `Option::map` on the extracted one-field constructor. Its only
payload is the zero-sized pulp token. -/
def features (available : Bool) : Action
  | 614,[] => probe available
  | 615,[.data 0 _,.fn 616] => some .absent
  | 615,[.data 1 _,.fn 616] => package.map Cell.present
  | _,_ => none

def detect (available : Bool) :=
  Code.evaluate (plain (features available)) Code.simdTry 3 []

theorem detect_eq (available : Bool) :
    detect available = some (if available then .present token else .absent) := by
  cases available
  · rfl
  · change package.map Cell.present = some (Cell.present token)
    rw [package_eq]
    rfl

theorem threshold_eq :
    Code.evaluate (plain (fun _ _ => none)) Code.primeThreshold 1 [] = some (globals 170) := rfl

end Plan

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

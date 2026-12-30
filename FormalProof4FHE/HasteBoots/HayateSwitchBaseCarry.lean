module
public import FormalProof4FHE.HasteBoots.HayateSwitchWideCall
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeBaseScalar
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePath

@[expose] public section
/-! Each mixed scalar lane has two carry chains. Run both helpers
on the exact low and high words, including the wrapping addition of
the high words before the call to add160. -/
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

namespace BaseDot
open Source.Code (Entry Path Total)

abbrev Chains := Acc × Acc
def pack (s : Chains) : V := .pair (tuple s.1) (tuple s.2)

def push (s : Acc) (a x : GoldWord) := plus s (a.val*x.val)
def output (s : Chains) := finish (merge s.1 s.2)

def add (xs : List V) := Code.evaluate (Code.plain calls) Code.baseAdd 2 xs
def done (xs : List V) := Code.evaluate (Code.plain calls) Code.baseFinish 4 xs

theorem add_run (s : Acc) (a x : GoldWord) :
    add [tuple s,gold a.val,gold x.val] = some (tuple (push s a x)) := by
  rw [add,calls_eq]
  change some (tuple (plus s ((a.val*x.val) % 2^128))) = _
  rw [Nat.mod_eq_of_lt (prod_lt a x)]
  rfl

theorem done_run (s : Chains) : done [pack s] = some (gold (output s).val) := by
  rw [done,calls_eq]
  rfl

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeReduction

@[expose] public section
/-! Live register invariants for the first half of Solinas::mul.
Run the actual widening helper and verify both high-word masks before
the initial conditional addition. -/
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

namespace Reduce
abbrev body := Code.solinasTimes
abbrev PathTo := Path sim body
abbrev Done := Total sim body

def args (x y : Pack) : List V := [.empty,token,reg (bits x),reg (bits y)]

def halves (z : Big) : Frame :=
  ⟨6,[(2,token),(5,reg modulus),(13,.pair (reg (lo z)) (reg (hi z)))],()⟩

theorem enter (x y : Pack) :
    (halves (full x y)).has (Code.invoke sim body 3 (args x y) ()) := by
  let m := Code.before sim body 2 (args x y) ()
  change Entry.has _ (Code.resume 13 6 ((Wide.run [token,reg (bits x),reg (bits y)]).map (·,m)))
  rw [Wide.run_eq _ _ (valid_bits _) (valid_bits _)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def halvesMid (z : Big) : Frame :=
  ⟨14,[(2,token),(5,reg modulus),(11,reg (lo z)),(12,reg (hi z)),(17,reg (mid z))],()⟩

def parts (z : Big) : Frame :=
  ⟨26,[(2,token),(5,reg modulus),(11,reg (lo z)),(17,reg (mid z)),(35,reg (top z))],()⟩

theorem split_mid (z : Big) : PathTo (halves z) 4 (halvesMid z) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  exact congrArg reg (funext fun i => middle (z i))

theorem split_high (z : Big) : PathTo (halvesMid z) 6 (parts z) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  exact congrArg reg (funext fun i => upper (z i))

def lowPart (z : Big) : Frame :=
  ⟨42,[(2,token),(5,reg modulus),(17,reg (mid z)),(46,reg (first z))],()⟩

theorem correction (z : Big) : PathTo (parts z) 8 (lowPart z) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,congrArg reg (corrected z),trivial⟩

end Reduce

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

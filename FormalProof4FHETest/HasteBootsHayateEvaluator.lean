module
meta import FormalProof4FHE.HasteBoots.HayateEvaluator
meta import FormalProof4FHE.HasteBoots.CanonicalPBS

/-!
# Executable trace regression

A small instance exercises rotations by 7 and 1 modulo 8, both
negacyclic signs, multiple gadget levels, the bias, decomposition
of the negative mask and extraction of a truncated mask. The last
check compares with the original coefficient-domain evaluator.
-/
namespace FormalProof4FHETest.HayateEvaluator

open FormalProof4FHE.HasteBoots
open FormalProof4FHE.HasteBoots.HayateEvaluator

private meta def key : NativePBS.PublicKey 97 4 2 2 3 :=
  ⟨fun i b j c t => (i.val + (if b then 3 else 2) + j.val + (if c then 9 else 5) + t.val : ℕ),
   fun j c t => (15 + j.val + (if c then 2 else 1) + t.val : ℕ)⟩

private meta def input : NativePBS.Inputs 97 2 :=
  (⟨![32,10],4⟩,⟨![56,7],77⟩)

private meta def t := trace 4 3 1 key input
private meta def y := NativeKeySwitch.extract (show 2 ≤ 4 by decide) t.finalStage.switched

#guard t.blind.length == 2
#guard List.ofFn (fun i => (t.accumulator false i).val) == [94,94,49,18]
#guard List.ofFn (fun i => (t.accumulator true i).val) == [56,70,39,78]
#guard List.ofFn (fun i => (t.finalStage.switched false i).val) == [12,8,33,75]
#guard List.ofFn (fun i => (t.finalStage.switched true i).val) == [65,96,36,96]
#guard List.ofFn (fun i => (y.mask i).val) == [12,22]
#guard y.body.val == 65
#guard y == CanonicalPBS.evaluate 4 3 1 (by decide) key input

end FormalProof4FHETest.HayateEvaluator

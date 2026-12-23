import FormalProof4FHE.LWE.GSWOneCircularHintGramFamily

/-! # A residual with cancellation between different products -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Example

def X : BatchTranscript (ZMod 4096) 4 4 :=
  (Matrix.of fun i j ↦ if i = j then 64 else 0, 0)

def pattern (i j : Fin 4) : ℤ :=
  if i.val / 2 = j.val / 2 then 0
  else if i.val % 2 = 1 ∧ j.val % 2 = 1 then -1 else 1

def C : Equation.Certificate 4 4 where
  mixed := {
    B := fun i j ↦ pattern i j + if i = 0 ∧ j = 1 then 16 else 0
    quad := { digits := fun _ ↦ ⟨0,0⟩, diag := 0, skew := 0, shift := 0 } }
  multiplier := 0

def R := Equation.remainder 0 X C 0 1 1024

theorem entries (i j : Fin 4) : R i j = 262144 * pattern i j := by
  revert i j
  decide +kernel

theorem separates : Valid C.mixed R 4096 1 1 120 ∧ ¬Valid C.mixed R 4096 0 1 120 := by
  have h : R = fun i j ↦ 262144 * pattern i j := funext fun i ↦ funext (entries i)
  rw [h]
  unfold Valid
  decide +kernel

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Example

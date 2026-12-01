module

public import FormalProof4FHE.HasteBoots.ApplicationKnowledge
public import FormalProof4FHE.HasteBoots.CanonicalPBS

@[expose] public section

/-!
# Application extraction for the corrected PBS relation

The extractor recomputes the public PBS output and its canonical execution
trace. Its correctness has no verifier, oracle, or hardness premise. The
probability identity can therefore be used with the actual adaptive execution
law once its false-output bound is established. This does not extract the
prover's committed tables or assert a native running-time bound.
-/

namespace FormalProof4FHE.HasteBoots.CanonicalPBSApplicationKnowledge

variable {q n dimension brLevels ksLevels : ℕ} [NeZero n]

/-- Public evaluation together with a witness for the corrected PBS relation. -/
def evaluate (brBits ksBits stride : ℕ) (shape : dimension ≤ n)
    (key : NativePBS.PublicKey q n dimension brLevels ksLevels)
    (input : NativePBS.Inputs q dimension) :
    NativePublic.Ciphertext q dimension × CanonicalPBS.Trace q n :=
  (CanonicalPBS.evaluate brBits ksBits stride shape key input,
    CanonicalPBS.makeTrace brBits ksBits stride key input)

theorem evaluate_valid (brBits ksBits stride : ℕ) (shape : dimension ≤ n)
    (key : NativePBS.PublicKey q n dimension brLevels ksLevels)
    (input : NativePBS.Inputs q dimension) :
    CanonicalPBS.Relation brBits ksBits stride shape key input
      (evaluate brBits ksBits stride shape key input).1
      (evaluate brBits ksBits stride shape key input).2 :=
  CanonicalPBS.makeTrace_valid brBits ksBits stride shape key input

/-- The application extractor depends only on the public key, input, and claim. -/
def extract (brBits ksBits stride : ℕ) (shape : dimension ≤ n)
    (key : NativePBS.PublicKey q n dimension brLevels ksLevels)
    (input : NativePBS.Inputs q dimension) (claimed : NativePublic.Ciphertext q dimension) :
    Option (CanonicalPBS.Trace q n) :=
  ApplicationKnowledge.extract (evaluate brBits ksBits stride shape) key input claimed

theorem succeeds_iff (brBits ksBits stride : ℕ) (shape : dimension ≤ n)
    (key : NativePBS.PublicKey q n dimension brLevels ksLevels)
    (input : NativePBS.Inputs q dimension) (claimed : NativePublic.Ciphertext q dimension) :
    (∃ trace, extract brBits ksBits stride shape key input claimed = some trace ∧
      CanonicalPBS.Relation brBits ksBits stride shape key input claimed trace) ↔
      CanonicalPBS.evaluate brBits ksBits stride shape key input = claimed :=
  ApplicationKnowledge.succeeds_iff (evaluate brBits ksBits stride shape)
    (CanonicalPBS.Relation brBits ksBits stride shape) key input claimed
    (evaluate_valid brBits ksBits stride shape key input)

theorem extracted_valid (brBits ksBits stride : ℕ) (shape : dimension ≤ n)
    (key : NativePBS.PublicKey q n dimension brLevels ksLevels)
    (input : NativePBS.Inputs q dimension) (claimed : NativePublic.Ciphertext q dimension)
    (trace : CanonicalPBS.Trace q n)
    (extracted : extract brBits ksBits stride shape key input claimed = some trace) :
    CanonicalPBS.Relation brBits ksBits stride shape key input claimed trace := by
  unfold extract ApplicationKnowledge.extract at extracted
  split at extracted
  · rename_i agrees
    have same := Option.some.inj extracted
    subst trace
    simpa only [← agrees] using evaluate_valid brBits ksBits stride shape key input
  · contradiction

/-- This identity permits arbitrary adaptive inputs and claims on one joint law. -/
theorem failure_measure_eq_falseOutput {Ω : Type*} [MeasurableSpace Ω]
    (law : MeasureTheory.Measure Ω) (brBits ksBits stride : ℕ) (shape : dimension ≤ n)
    (key : NativePBS.PublicKey q n dimension brLevels ksLevels)
    (inputs : Ω → NativePBS.Inputs q dimension)
    (claims : Ω → NativePublic.Ciphertext q dimension) (accept : Ω → Prop) :
    law {ω | accept ω ∧ ¬ ∃ trace,
      extract brBits ksBits stride shape key (inputs ω) (claims ω) = some trace ∧
        CanonicalPBS.Relation brBits ksBits stride shape key (inputs ω) (claims ω) trace} =
      law {ω | accept ω ∧ CanonicalPBS.evaluate brBits ksBits stride shape key (inputs ω) ≠ claims ω} :=
  ApplicationKnowledge.failure_measure_eq_falseOutput law (evaluate brBits ksBits stride shape)
    (CanonicalPBS.Relation brBits ksBits stride shape) key inputs claims accept
    (evaluate_valid brBits ksBits stride shape key)


/-- The same public extractor turns an actual accepted-wrong-output bound
into an application-trace knowledge bound on that exact computation. -/
theorem failure_probability_le {Ω : Type} (computation : ProbComp Ω)
    (accept : Ω → Prop) (brBits ksBits stride : ℕ) (shape : dimension ≤ n)
    (key : NativePBS.PublicKey q n dimension brLevels ksLevels)
    (input : NativePBS.Inputs q dimension) (claimed : NativePublic.Ciphertext q dimension)
    (epsilon : ENNReal)
    (bound : Pr{let returned ← computation}[
      accept returned ∧ claimed ≠ CanonicalPBS.evaluate brBits ksBits stride shape key input] ≤ epsilon) :
    Pr{let returned ← computation}[accept returned ∧ ¬∃ trace,
      extract brBits ksBits stride shape key input claimed = some trace ∧
        CanonicalPBS.Relation brBits ksBits stride shape key input claimed trace] ≤ epsilon := by
  have events : (fun returned => accept returned ∧ ¬∃ trace,
      extract brBits ksBits stride shape key input claimed = some trace ∧
        CanonicalPBS.Relation brBits ksBits stride shape key input claimed trace) =
      (fun returned => accept returned ∧ claimed ≠ CanonicalPBS.evaluate brBits ksBits stride shape key input) := by
    funext returned
    apply propext
    rw [succeeds_iff,ne_comm]
  rw [events]
  exact bound

end FormalProof4FHE.HasteBoots.CanonicalPBSApplicationKnowledge

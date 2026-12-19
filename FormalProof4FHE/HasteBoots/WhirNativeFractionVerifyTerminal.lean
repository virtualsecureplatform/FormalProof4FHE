module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyPhase

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyTerminal
open WhirNativeFractionAuthBase (thenNext)
open WhirGoldFour (K)
open WhirProofRounds (Final draw commit authenticate finish accumulate compareAll)
open WhirProofProgram (each ensure)
open WhirForkExecution (Check next)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript)
noncomputable section

variable (tr : Transcript) (p : Final) (ctx root : Digest)
    (omega : K) (alpha : Fin 1 → K) (weight : ℕ → K) (sigma : K)

def terminalPath : Check (List ℕ) :=
  next (draw (commit p tr) p.nonce 18 13 34) fun a =>
  next (authenticate ctx root 3 13 a.unique p.opening) fun _ =>
  .pure (some a.unique)

def terminalChecks (js : List ℕ) : Check Unit :=
  next (each (compareAll p omega alpha js) js) fun _ =>
    ensure (accumulate p weight 64 = sigma) (.pure (some ()))

theorem decompose :
    finish tr p ctx root 18 omega alpha weight sigma =
      next (terminalPath tr p ctx root) (terminalChecks p omega alpha weight sigma) := by
  rw [terminalPath,thenNext,finish]
  congr 1
  funext a
  rw [thenNext]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyTerminal

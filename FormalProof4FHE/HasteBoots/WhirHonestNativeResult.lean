module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRun

@[expose] public section
/-! Use the actual final blind rotation state and certify every fixed result of setup. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeResult
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus Goldilocks)
open NativeBlindRotation (Cipher run)
open WhirPbsRows (Ciphertext)
open WhirHonestHeader (Header)
open WhirHonestNativePublic (Trusted Binding)
open WhirHonestNativeDirect (verifier accepts)
open WhirHonestNativeRun (Output)
open WhirHonestDecoderPublic (parse)
open WhirHonestStreamProfile (profile)
open WhirGoldFour (K)
open OracleProgram (Program)
noncomputable section

structure Roots where
  coefficients : Fin 17 → Digest
  inputs : Fin 2 → Digest
  accumulators : Fin 4 → Digest

variable (t : Trusted) (x y : Ciphertext 728)

def accumulator : Cipher goldilocksModulus 1024 :=
  let front := NativePublic.frontend (n := 1024) 1 x y
  run 8 (NativePBS.controls t.key front) (NativePBS.initial front)

def output := NativeKeySwitch.extract (by decide : 728 ≤ 1024)
  (CanonicalKeySwitch.switch 5 t.key.switching (NativePBS.bias (accumulator t x y)))

def binding (r : Roots) : Binding :=
  let a := accumulator t x y
  ⟨r.coefficients,r.inputs,r.accumulators,Fin.append (a false) (a true)⟩

theorem first (r : Roots) (i : Fin 1024) :
    (binding t x y r).finalRow (Fin.castAdd 1024 i) = accumulator t x y false i :=
  Fin.append_left (accumulator t x y false) (accumulator t x y true) i

theorem second (r : Roots) (i : Fin 1024) :
    (binding t x y r).finalRow (Fin.natAdd 1024 i) = accumulator t x y true i :=
  Fin.append_right (accumulator t x y false) (accumulator t x y true) i

def header (prior : WhirHonestCommitPlan.Gap) (cursor : Fin 32265) : Header :=
  ⟨prior.frames,prior.valid,15,⟨cursor.val,cursor.isLt.trans_le (by decide)⟩,1745⟩

variable (o : Output t x y)

abbrev publicPlan := verifier t x y o.c o.a o.i

theorem canonical : (WhirHonestNativePublic.message t o.c x y o.a).2.2 = output t x y := rfl

def success (r : Roots) (prior : WhirHonestCommitPlan.Gap) (cursor : Fin 32265) (f : ℕ → K) :=
  accepts t x y o.c o.a o.i (binding t x y r) (header prior cursor) f

theorem honest (r : Roots) (prior : WhirHonestCommitPlan.Gap) (cursor : Fin 32265) (f : ℕ → K) :
    law {w | ¬ success t x y o r prior cursor f w} ≤ 1 / 2^128 :=
  WhirHonestNativeDirect.completeness t x y o.c o.a o.i _ _ f o.fuel o.dim

theorem sound (q : Program (WhirHonestParentSubmission.Submission (profile o.c))) :
    law (WhirHonestParentSubmission.forged (profile o.c) (parse (publicPlan t x y o)) 9 q) ≤
      1 / 2^80 := by
  have h := WhirHonestNativeDirect.sound t x y o.c o.a o.i o.budget q
  rwa [o.fuel] at h

theorem checked {X : Type} (q : Program X) (submit : X → WhirHonestStreamDesign.Request) :
    law (WhirHonestParentChecked.forged (profile o.c) (parse (publicPlan t x y o)) 9 q submit) ≤
      1 / 2^80 := by
  have h := WhirHonestNativeDirect.checked t x y o.c o.a o.i o.budget q submit
  rwa [o.fuel] at h

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeResult

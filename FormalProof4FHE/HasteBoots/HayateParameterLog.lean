module
public import FormalProof4FHE.HasteBoots.HayateRecordedNames

@[expose] public section
/-!
# Parameter digests on the two paths

The public inputs are the serialized parameter structures. The
domain tags, Goldilocks modulus string, extension degree and integer
encoding follow the matrix, WHIR and LiftWHIR hash callers.
-/
namespace FormalProof4FHE.HasteBoots.HayateParameterLog

open InputIndexedOracle (Input World)
open NativeTranscript (utf8)
open NativeRootMessage (Digest)
open TranscriptFrame (littleEndian)
open HayateRecordedNames (Main Key)
open HayateLocations (Version)
open HayateDigestLog (Test logged asked receipt matrixInput whirInput liftInput)
open HayateXofReader (Verifier)
open HayateArchive (book cache)
open scoped Classical
noncomputable section

structure Parameters where
  rotation : Input
  rotationHelper : Input
  switching : Input
  switchingHelper : Input
  inner : Input
  lifted : Input
  plain : Input

def modulus := utf8 "18446744069414584321"

theorem length : modulus.length = 20 := by decide

def innerInput (p : Input) := whirInput ([20] ++ modulus ++ [6] ++ p)

def liftedInput (p : Input) := liftInput (littleEndian 8 20 ++ modulus ++ littleEndian 8 6 ++ p)

variable {k n : ℕ} {v : Version} {S : Type}

structure Rotation (test : Test) (p : Parameters) (a : Main v k) : Prop where
  matrix : test (matrixInput p.rotation) a.matrix
  inner : test (innerInput p.inner) a.inner
  outer : test (liftedInput p.lifted) a.header.context

structure Switching (test : Test) (p : Parameters) (a : Key k) : Prop where
  matrix : test (matrixInput p.switching) a.matrix
  inner : test (innerInput p.plain) a.header.context

variable (machine : Verifier n S) (w : World) (u : S) (j : ℕ)

theorem matrix (x : Input) (d : Digest) :
    logged (cache (book machine w u j)) (matrixInput x) d ↔ asked machine w u j (matrixInput x) d :=
  receipt _ _ _ _ _ _ (HayateHashInputs.matrixParameters x)

theorem inner (x : Input) (d : Digest) :
    logged (cache (book machine w u j)) (innerInput x) d ↔ asked machine w u j (innerInput x) d :=
  receipt _ _ _ _ _ _ (HayateHashInputs.whirParameters _)

theorem lifted (x : Input) (d : Digest) :
    logged (cache (book machine w u j)) (liftedInput x) d ↔ asked machine w u j (liftedInput x) d :=
  receipt _ _ _ _ _ _ (HayateHashInputs.liftParameters _)

theorem rotation (p : Parameters) (a : Main v k) :
    Rotation (logged (cache (book machine w u j))) p a ↔ Rotation (asked machine w u j) p a := by
  constructor
  · intro ok
    exact ⟨(matrix ..).mp ok.matrix,(inner ..).mp ok.inner,(lifted ..).mp ok.outer⟩
  intro ok
  exact ⟨(matrix ..).mpr ok.matrix,(inner ..).mpr ok.inner,(lifted ..).mpr ok.outer⟩

theorem switching (p : Parameters) (a : Key k) :
    Switching (logged (cache (book machine w u j))) p a ↔ Switching (asked machine w u j) p a := by
  constructor
  · intro ok
    exact ⟨(matrix ..).mp ok.matrix,(inner ..).mp ok.inner⟩
  intro ok
  exact ⟨(matrix ..).mpr ok.matrix,(inner ..).mpr ok.inner⟩

end
end FormalProof4FHE.HasteBoots.HayateParameterLog

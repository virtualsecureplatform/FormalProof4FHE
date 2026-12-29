module
public import FormalProof4FHE.HasteBoots.HayateStatementWords
public import FormalProof4FHE.HasteBoots.HayateParameterLog

@[expose] public section
/-!
# Serialized public parameters for the SHAKE256-512 NAND profile

The serialized setup contains the matrix contexts and the ordered
bootstrapping and switching key roots. The parent repeats the inner
setup and the switching frame repeats its key section. All these
comparisons are on bytes. Only ciphertext coefficients are reduced.
-/
namespace FormalProof4FHE.HasteBoots.HayateSetupBytes

open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest)
open NativeByteCodec (digest)
open NativeTranscript (utf8)
open NativePrefixCodec (Codec fixed product)
open HayatePayload (prefixed ordinal)
open HayateParameterLog (Parameters)
open HayateDigestLog (Test matrixInput)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

abbrev Roots (n : ℕ) := Fin n → Digest

def roots (n : ℕ) (fit : n < 2^64) := fixed digest n fit
def params (xs : List ℕ) : Input := xs.flatMap ordinal

abbrev Switching := Digest × Roots 13
abbrev Setup := Roots 16 × Digest × Switching

def switching : Codec Switching :=
  prefixed (params [1024,728,5,1]) (product digest (roots 13 (by decide)))

def setup : Codec Setup :=
  prefixed (params [1024,728,8,5,1,1])
    (product (roots 16 (by decide))
      (product digest (prefixed (params [1024,728,8]) switching)))

def suite := utf8 "shake256-512-v1"

def expected (profile : Digest) (s : Setup) :=
  digest.encode profile ++ ordinal suite.length ++ suite ++ setup.encode s ++ [0]

theorem expected_inj (profile : Digest) : Function.Injective (expected profile) := by
  intro x y eq
  unfold expected at eq
  exact setup.encode_injective (List.append_cancel_left (List.append_cancel_right eq))

def mainContexts (s : Setup) (a b : Digest) : Roots 17 := fun i =>
  if i.val < 11 then (if i.val = 5 then a else s.2.1) else
    if i.val = 16 then b else s.2.2.1

def keyContexts (s : Switching) (b : Digest) : Roots 6 := fun i =>
  if i.val = 5 then b else s.1

def Receipts (test : Test) (p : Parameters) (s : Setup) (z : Roots 17) :=
  z = mainContexts s (z 5) (z 16) ∧
  test (matrixInput p.rotation) s.2.1 ∧ test (matrixInput p.rotationHelper) (z 5) ∧
  test (matrixInput p.switching) s.2.2.1 ∧ test (matrixInput p.switchingHelper) (z 16)

theorem positions (test : Test) (p : Parameters) (s : Setup) (z : Roots 17)
    (ok : Receipts test p s z) (i : Fin 17) :
    test (matrixInput (if i.val < 11 then
      (if i.val = 5 then p.rotationHelper else p.rotation)
      else if i.val = 16 then p.switchingHelper else p.switching)) (z i) := by
  obtain ⟨e,rot,rh,sw,sh⟩ := ok
  rw [congrFun e i]
  unfold mainContexts
  split
  · split <;> assumption
  split <;> assumption

theorem switch_positions (test : Test) (p : Parameters) (s : Setup) (z : Roots 17)
    (ok : Receipts test p s z) (i : Fin 6) :
    test (matrixInput (if i.val = 5 then p.switchingHelper else p.switching))
      (keyContexts s.2.2 (z 16) i) := by
  unfold keyContexts
  split
  · exact ok.2.2.2.2
  exact ok.2.2.2.1

end
end FormalProof4FHE.HasteBoots.HayateSetupBytes

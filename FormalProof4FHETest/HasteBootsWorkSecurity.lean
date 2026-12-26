module
import all FormalProof4FHE.HasteBoots.WhirHonestWorkNative

-- Pin the pure command bound at the registered decoder, including Q = 1.
namespace FormalProof4FHE.HasteBoots.WorkSecurityAudit
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeSources (Bound)
open WhirHonestNativeStagePair (rotation switching)
open WhirHonestNativeSchema (blind switchBank)
open WhirHonestNativeConfig (Context build)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeRoute (publicDecoder)
open WhirHonestStreamProfile (profile)
open WhirHonestNativeVeil (Tail)
open WhirGoldFour (K)
open WhirOtp (Memory)
open OracleProgram (Program)
open WhirHonestStreamDesign (Request)
open WhirHonestNativePairedSetup (mask)

variable (t : Trusted) (x y : Ciphertext 728) (a : Fin 18 → Digest) (b : Fin 25 → Digest)
    (c : Context) (mem first second : Memory) (m : ℕ → K) (tail : Tail) (u : Blinding 25)
    (h : Bound t x y a b)

local notation "L" => rotation t x y a b h
local notation "R" => switching t x y a b h
local notation "V" => mask m tail
local notation "F" => install V L
local notation "G" => install u R
local notation "D" => publicDecoder t x y c (blind a) (switchBank b) F G mem first second

local notation "P" => profile (WhirHonestNativeSeed.Recipe.c (build c (blind a) (switchBank b) F G mem first second))

example {X : Type} (p : Program X) (route : X → Request) (Q : ℕ) (pos : 1 ≤ Q) :
    law (WhirHonestWorkChecked.forged P D 9 p route Q) ≤ (Q : ENNReal) / 2^128 :=
  ((WhirHonestWorkNative.fixed t x y a b c mem first second m tail u h).2 p route).2.1 Q pos

end FormalProof4FHE.HasteBoots.WorkSecurityAudit

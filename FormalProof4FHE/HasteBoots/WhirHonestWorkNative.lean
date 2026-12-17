module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskTheorem
public import FormalProof4FHE.HasteBoots.WhirHonestWorkOutput

@[expose] public section
/-! Instantiate the work estimates at the registered v13 decoder. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkNative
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
noncomputable section

open WhirHonestNativePairedSetup (mask)
open WhirHonestNativeResult (Roots)
open WhirHonestParentChecked (forged)
open WhirHonestStreamDesign (Request)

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

open WhirHonestNativeMaskProtocol (passes)

def Guarantees :=
  (∀ (rs : Roots) (i : Fin 32265) (v : ℕ → K),
    law {w | ¬ passes t x y a b c mem first second m tail u h rs i v w} ≤ 1 / 2^128) ∧
  ∀ {X : Type} (q : Program X) (route : X → Request),
    law (forged P D 9 q route) ≤ 1 / 2^88 ∧
    (∀ Q : ℕ, 72 ≤ Q → law (WhirHonestWorkChecked.forged P D 9 q route Q) ≤ (Q : ENNReal) / 2^128) ∧
    ∀ W : ℕ, law (WhirHonestWorkOutput.sent P D q route W) ≤ (W : ENNReal) / 2^128

theorem fixed : Guarantees t x y a b c mem first second m tail u h := by
  refine ⟨(WhirHonestNativeMaskTheorem.fixed t x y a b c mem first second m tail u h).1,?_⟩
  intro X q route
  exact ⟨WhirHonestWorkLow.original P D q route le_rfl,
    WhirHonestWorkLow.work P D q route le_rfl,
    WhirHonestWorkOutput.work P D q route le_rfl⟩

variable (s : World)
local notation "T" => WhirHonestNativeKeys.install t s c.lc c.rc
local notation "A" => WhirHonestNativeRegistry.rotation t x y s c.lc
local notation "B" => WhirHonestNativeKeys.commitments t x y s c.rc

def Prepared := ∃ ok : Bound T x y A B, Guarantees T x y A B c mem first second m tail u ok

theorem setup :
    law {z | ¬ Prepared t x y c mem first second m tail u z} ≤ 1 / 2^460 := by
  refine (measure_mono ?_).trans (WhirHonestNativeRootRisk.bound t x y c.lc c.rc)
  intro z bad ok
  exact bad ⟨ok,fixed _ _ _ _ _ _ _ _ _ _ _ _ ok⟩
end
end FormalProof4FHE.HasteBoots.WhirHonestWorkNative

module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskResult
public import FormalProof4FHE.HasteBoots.WhirHonestNativeStagePair
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRecovery
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRootRisk

@[expose] public section
/-! Specialize both openings and the public decoder to the registered comparison
stages. Setup and online worlds have separate quantifiers. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativePairedSetup
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeSources (Bound)
open WhirHonestNativeStagePair (rotation switching)
open WhirHonestNativeSchema (blind switchBank)
open WhirHonestNativeConfig (Context build)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativePairedRun (Both)
open WhirHonestNativeRoute (publicDecoder checked)
open WhirHonestNativeRecovery (Recovered recover)
open WhirHonestStreamProfile (profile)
open WhirHonestNativeVeil (Tail)
open WhirGoldFour (K)
open WhirOtp (Memory)
open OracleProgram (Program)
noncomputable section

def mask (m : ℕ → K) (tail : Tail) : Blinding 186 := ⟨m,tail,0⟩

variable (t : Trusted) (x y : Ciphertext 728) (a : Fin 18 → Digest) (b : Fin 25 → Digest)
    (c : Context) (mem first second : Memory) (m : ℕ → K) (tail : Tail) (u : Blinding 25)
    (h : Bound t x y a b)

local notation "L" => rotation t x y a b h
local notation "R" => switching t x y a b h
local notation "V" => mask m tail
local notation "F" => install V L
local notation "G" => install u R
local notation "D" => publicDecoder t x y c (blind a) (switchBank b) F G mem first second

def Online (w : World) :=
  Both t x y c (blind a) (switchBank b) L R mem first second V u w ∧
  WhirHonestNativePairedJob.Combined t x y c (blind a) (switchBank b) L R mem first second V u w ∧
  WhirHonestNativeMaskDelivery.Delivered t x y c (blind a) (switchBank b) L R mem first second V u w ∧
  WhirHonestNativeMaskOnline.Connected t x y c (blind a) (switchBank b) L R mem first second V u w ∧
  WhirHonestNativeMaskResult.Conditional t x y c (blind a) (switchBank b) L R mem first second V u w ∧
  Recovered t x y c (blind a) (switchBank b) F G mem first second w

def Guarantees :=
  law {w | ¬ Online t x y a b c mem first second m tail u h w} ≤ 1 / 2^128 ∧
  ∀ {X : Type} (q : Program X) (route : X → WhirHonestStreamDesign.Request),
    law (WhirHonestParentChecked.forged
      (profile (build c (blind a) (switchBank b) F G mem first second).c) D 9 q route) ≤ 1 / 2^80

theorem online (w : World)
    (ok : Both t x y c (blind a) (switchBank b) L R mem first second V u w) :
    Online t x y a b c mem first second m tail u h w := by
  have pair := WhirHonestNativePairedJob.checked t x y c (blind a) (switchBank b) L R
    mem first second V u w ok
  have done := WhirHonestNativeMaskDelivery.sent t x y c (blind a) (switchBank b) L R
    mem first second V u w ok.prelude.sample pair
  have linked := WhirHonestNativeMaskOnline.linked t x y c (blind a) (switchBank b) L R
    mem first second V u w ok.prelude done
  have conditional := WhirHonestNativeMaskResult.conditional t x y c (blind a) (switchBank b) L R
    mem first second V u w linked
  exact ⟨ok,pair,done,linked,conditional,recover t x y c (blind a) (switchBank b) F G mem first second w ok.prelude⟩

theorem fixed : Guarantees t x y a b c mem first second m tail u h := by
  refine ⟨(measure_mono ?_).trans (WhirHonestNativePairedRun.bound t x y c
    (blind a) (switchBank b) L R mem first second V u rfl rfl rfl),
    fun q route => checked t x y c (blind a) (switchBank b) F G mem first second q route⟩
  exact fun w bad ok => bad (online t x y a b c mem first second m tail u h w ok)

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
end FormalProof4FHE.HasteBoots.WhirHonestNativePairedSetup

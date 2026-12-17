module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSender
public import FormalProof4FHE.HasteBoots.WhirHonestNativePairedSetup

@[expose] public section
/-! Separate honest sender failure from rejection of a generated request for one fixed decoder. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskProtocol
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

open WhirHonestNativePairedSetup (mask Online)
open WhirHonestNativeResult (Roots)
open WhirHonestParentChecked (accepted forged)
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
local notation "good" => Online t x y a b c mem first second m tail u h

def send (rs : Roots) (i : Fin 32265) (v : ℕ → K) (w : World) : Option Request :=
  WhirHonestNativeMaskSender.send t x y c (blind a) (switchBank b) L R mem first second V u w rs i v

local notation "sender" => send t x y a b c mem first second m tail u h

def rejected := {w | ∃ rs i v q, sender rs i v w = some q ∧ ¬ accepted P D 9 q w}

theorem correct (w : World) (ok : good w) (rs : Roots) (i : Fin 32265) (v : ℕ → K)
    (q : Request) (eq : sender rs i v w = some q) : accepted P D 9 q w := by
  obtain ⟨_,_,_,_,generated,_⟩ := ok
  exact WhirHonestNativeMaskSender.correct t x y c (blind a) (switchBank b) L R mem first second
    V u w rs i v generated q eq

variable (rs : Roots) (i : Fin 32265) (v : ℕ → K)

def passes (w : World) := ∃ q, sender rs i v w = some q ∧ accepted P D 9 q w

def unfinished := {w | good w ∧ sender rs i v w = none}

theorem fixed :
    law (rejected t x y a b c mem first second m tail u h) ≤ 1 / 2^128 ∧
    law {w | ¬ passes t x y a b c mem first second m tail u h rs i v w} ≤
      1 / 2^128 + law (unfinished t x y a b c mem first second m tail u h rs i v) ∧
    ∀ {X : Type} (q : Program X) (route : X → Request), law (forged P D 9 q route) ≤ 1 / 2^80 := by
  have both := WhirHonestNativePairedSetup.fixed t x y a b c mem first second m tail u h
  refine ⟨(measure_mono ?_).trans both.1, (measure_mono ?_).trans
    ((measure_union_le _ _).trans (add_le_add both.1 le_rfl)), both.2⟩
  · rintro w ⟨r,j,f,q,eq,no⟩ ok
    exact no (correct t x y a b c mem first second m tail u h w ok r j f q eq)
  · intro w fail
    by_cases ok : good w
    · cases eq : sender rs i v w with
      | none => exact Or.inr ⟨ok,eq⟩
      | some q =>
        exact (fail ⟨q,eq,correct t x y a b c mem first second m tail u h w ok rs i v q eq⟩).elim
    · exact Or.inl ok
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskProtocol

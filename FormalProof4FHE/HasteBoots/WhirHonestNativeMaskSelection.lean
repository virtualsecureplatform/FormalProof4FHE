module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCover
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskProtocol

@[expose] public section
/-! Reduce completeness to selecting two explicit programs within the observation budget. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSelection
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

open WhirHonestNativeMaskTarget (Plan)
open WhirHonestNativeMaskTrace (Programs)
open WhirHonestNativeMaskProtocol (passes)
open WhirHonestNativeMaskBudget (Ready)
open WhirHonestAdaptivePlan (value cost)

variable (rs : Roots) (i : Fin 32265) (v : ℕ → K)
local notation "ok" => Ready t x y a b c mem first second m tail u h

def Selects (pick : Program Plan) :=
  ∀ w, ok w → cost pick w ≤ 2^47 ∧
    WhirHonestNativeMaskCover.matchesPlan t x y c (blind a) (switchBank b) L R mem first second
      V u w rs i v (value pick w)

theorem completeness (pick : Program Plan)
    (hit : Selects t x y a b c mem first second m tail u h rs i v pick) :
    law {w | ¬ passes t x y a b c mem first second m tail u h rs i v w} ≤ 1 / 2^128 := by
  refine (measure_mono ?_).trans (WhirHonestNativeMaskBudget.bound t x y a b c mem first second
    m tail u h pick Programs.draw Programs.post)
  rintro w bad ⟨pre,cover⟩
  obtain ⟨price,matchJob⟩ := hit w pre
  obtain ⟨on,nonce⟩ := pre
  have valid := on
  obtain ⟨_,_,_,_,done,_⟩ := valid
  obtain ⟨⟨draw,post⟩,sufficient⟩ := WhirHonestNativeMaskCover.correct t x y c (blind a)
    (switchBank b) L R mem first second V u w rs i v done (value pick w) matchJob nonce
  have small : (2^47 : ℕ) + 2^29 ≤ 2^48 := by decide
  have safe := cover ⟨(Nat.add_le_add price draw).trans small,(Nat.add_le_add price post).trans small⟩
  obtain ⟨q,eq⟩ := Option.ne_none_iff_exists'.mp (sufficient safe)
  exact bad ⟨q,eq,WhirHonestNativeMaskProtocol.correct t x y a b c mem first second m tail u h
    w on rs i v q eq⟩
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSelection

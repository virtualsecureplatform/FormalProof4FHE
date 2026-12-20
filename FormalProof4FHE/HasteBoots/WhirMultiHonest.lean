module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskTheorem

@[expose] public section
/-! The roots, cursor and mask may depend on previous oracle observations. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiHonest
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

open WhirHonestNativeMaskSelector (selector selects)
open WhirHonestAdaptivePlan (result charge)

structure Choice where
  roots : Roots
  cursor : Fin 32265
  vec : ℕ → K

def pick (j : Choice) := selector t x y c (blind a) (switchBank b) L R mem first second V u
  j.roots j.cursor j.vec

/-- Retain the preconditions of the verifier on the same history used
for honest delivery. Both facts follow from the same sampling event. -/
def rejected (p : Program Choice) (w : World) :=
  let j := value p w
  cost p w ≤ 2^46 ∧ ¬ (Ready t x y a b c mem first second m tail u h w ∧
    passes t x y a b c mem first second m tail u h j.roots j.cursor j.vec w)

theorem adaptive (p : Program Choice) :
    law {w | rejected t x y a b c mem first second m tail u h p w} ≤ 1 / 2^128 := by
  let plan := OracleProgram.bind p (pick t x y a b c mem first second m tail u h)
  refine (measure_mono ?_).trans (WhirHonestNativeMaskBudget.bound t x y a b c mem first second
    m tail u h plan Programs.draw Programs.post)
  rintro w ⟨small,bad⟩ ⟨pre,cover⟩
  let j := value p w
  obtain ⟨price,matchJob⟩ := selects t x y c (blind a) (switchBank b) L R mem first second V u w
    j.roots j.cursor j.vec pre.1.1.prelude
  have low : cost plan w ≤ 2^46 + 2^47 := by
    unfold plan
    rw [charge]
    exact Nat.add_le_add small price
  have eq : value plan w = value (pick t x y a b c mem first second m tail u h j) w :=
    result ..
  obtain ⟨on,nonce⟩ := pre
  have valid := on
  obtain ⟨_,_,_,_,done,_⟩ := valid
  obtain ⟨⟨draw,post⟩,sufficient⟩ := WhirHonestNativeMaskCover.correct t x y c (blind a)
    (switchBank b) L R mem first second V u w j.roots j.cursor j.vec done (value plan w)
    (by rw [eq];exact matchJob) nonce
  have room : (2^46 : ℕ) + 2^47 + 2^29 ≤ 2^48 := by decide
  have safe := cover ⟨(Nat.add_le_add low draw).trans room,(Nat.add_le_add low post).trans room⟩
  obtain ⟨q,hit⟩ := Option.ne_none_iff_exists'.mp (sufficient safe)
  exact bad ⟨⟨on,nonce⟩,q,hit,WhirHonestNativeMaskProtocol.correct t x y a b c mem first second m tail u h
    w on j.roots j.cursor j.vec q hit⟩

end
end FormalProof4FHE.HasteBoots.WhirMultiHonest

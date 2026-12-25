module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifySelection
public import FormalProof4FHE.HasteBoots.WhirMultiHonest

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyIssued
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
open WhirHonestNativeMaskPrice (registeredLimit registered_le onlineLimit onlineLimit_le)
open WhirHonestAdaptivePlan (value cost)

open WhirHonestNativeMaskSelector (selector selects)
open WhirHonestAdaptivePlan (result charge)

open WhirMultiHonest (Choice pick)
open WhirHonestNativeMaskProtocol (send)
open WhirNativeFractionVerifyOnline renaming Online → Prepared

def Issued (p : Program Choice) (w : World) :=
  let j := value p w
  Prepared t x y c (blind a) (switchBank b) L R mem first second V u w ∧
    ∃ q, send t x y a b c mem first second m tail u h j.roots j.cursor j.vec w = some q

/-- Budget the preparation needed by the verifier and the entire search
on the same shared history. This includes both prelude and postlude draws. -/
theorem availableRegistered (p : Program Choice) :
    law {w | cost p w ≤ 2^46 ∧ ¬ Issued t x y a b c mem first second m tail u h p w} ≤
      registeredLimit := by
  let plan := OracleProgram.bind p (pick t x y a b c mem first second m tail u h)
  refine (measure_mono ?_).trans (WhirHonestNativeMaskBudget.boundRegistered t x y a b c mem first second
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
  exact bad ⟨⟨⟨on.1.prelude.sample,nonce⟩,on.2.2.2.1⟩,q,hit⟩

theorem availableTight (p : Program Choice) :
    law {w | cost p w ≤ 2^46 ∧ ¬ Issued t x y a b c mem first second m tail u h p w} ≤
      onlineLimit :=
  (availableRegistered t x y a b c mem first second m tail u h p).trans registered_le

theorem available (p : Program Choice) :
    law {w | cost p w ≤ 2^46 ∧ ¬ Issued t x y a b c mem first second m tail u h p w} ≤
      1 / 2^128 :=
  (availableTight t x y a b c mem first second m tail u h p).trans onlineLimit_le

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyIssued

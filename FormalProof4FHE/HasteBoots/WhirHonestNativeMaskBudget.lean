module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSlotPrice
public import FormalProof4FHE.HasteBoots.WhirHonestNativePairedSetup

@[expose] public section
/-! Use a common nonce event for the main openings and the final auxiliary response. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskBudget
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeSources (Bound)
open WhirHonestNativeStagePair (rotation switching)
open WhirHonestNativeSchema (blind switchBank)
open WhirHonestNativeConfig (Context build)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeVeil (Tail)
open WhirGoldFour (K)
open WhirOtp (Memory)
open OracleProgram (Program)
noncomputable section

open WhirHonestNativePairedSetup (mask Online)

variable (t : Trusted) (x y : Ciphertext 728) (a : Fin 18 → Digest) (b : Fin 25 → Digest)
    (c : Context) (mem first second : Memory) (m : ℕ → K) (tail : Tail) (u : Blinding 25)
    (h : Bound t x y a b)

local notation "L" => rotation t x y a b h
local notation "R" => switching t x y a b h
local notation "V" => mask m tail
local notation "F" => install V L
local notation "G" => install u R
open WhirHonestNativeMaskPrice (reserve registeredLimit registered_le onlineLimit onlineLimit_le)
open WhirHonestNativeSeed (setup ready)
open WhirHonestNativeMaskRisk (Within Covered)
open WhirHonestMining (Good)
open WhirHonestNativePairedRun (verified)
open WhirHonestNativePairedSetup (online)
open WhirHonestDrawSelector (Task)
open WhirHonestChain (Nonces)
open WhirForkExecution (Check)
local notation "good" => Online t x y a b c mem first second m tail u h

def Ready (w : World) := good w ∧ Good (if c.pow18 then 18 else 17) 267 w

theorem reservedRegistered :
    law {w | ¬ Ready t x y a b c mem first second m tail u h w} + reserve ≤ registeredLimit := by
  let conf := build c (blind a) (switchBank b) F G mem first second
  have limit := WhirHonestNativeSlotPrice.total t x y conf
  have early := WhirHonestNativeShared.raw t x y c (blind a) (switchBank b) F G mem first second
  have main := WhirHonestNativePairedRun.risk t x y c (blind a) (switchBank b) L R mem first second V u
  refine (add_le_add ((measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add early main))) le_rfl).trans limit
  intro w bad
  by_cases hit : WhirHonestNativeShared.Success t x y c (blind a) (switchBank b) F G mem first second w
  · right
    intro safe
    have both := verified t x y c (blind a) (switchBank b) L R mem first second V u
      rfl rfl rfl w hit safe
    exact bad ⟨online t x y a b c mem first second m tail u h w both,safe.2.2.2⟩
  · exact Or.inl hit

theorem reservedTight :
    law {w | ¬ Ready t x y a b c mem first second m tail u h w} + reserve ≤ onlineLimit :=
  (reservedRegistered t x y a b c mem first second m tail u h).trans registered_le

theorem reserved :
    law {w | ¬ Ready t x y a b c mem first second m tail u h w} + reserve ≤ 1 / 2^128 :=
  (reservedTight t x y a b c mem first second m tail u h).trans onlineLimit_le

variable {X : Type} {n m' : ℕ} (pick : Program X) (draw : X → Program (Task n m' 11))
    (post : X → Check Nonces)

theorem boundRegistered :
    law {w | ¬ (Ready t x y a b c mem first second m tail u h w ∧
      (Within (2^48) pick draw post w → Covered c.profile 9 pick draw post w))} ≤ registeredLimit := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add le_rfl (WhirHonestNativeMaskRisk.bound c.profile 9 (2^48) pick draw post
      (by decide))).trans (reservedRegistered t x y a b c mem first second m tail u h)))
  intro w bad
  by_cases ok : Ready t x y a b c mem first second m tail u h w
  · right
    by_contra no
    exact bad ⟨ok,fun size => by by_contra out; exact no ⟨size,out⟩⟩
  · exact Or.inl ok

theorem boundTight :
    law {w | ¬ (Ready t x y a b c mem first second m tail u h w ∧
      (Within (2^48) pick draw post w → Covered c.profile 9 pick draw post w))} ≤ onlineLimit :=
  (boundRegistered t x y a b c mem first second m tail u h pick draw post).trans registered_le

theorem bound :
    law {w | ¬ (Ready t x y a b c mem first second m tail u h w ∧
      (Within (2^48) pick draw post w → Covered c.profile 9 pick draw post w))} ≤ 1 / 2^128 :=
  (boundTight t x y a b c mem first second m tail u h pick draw post).trans onlineLimit_le
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskBudget

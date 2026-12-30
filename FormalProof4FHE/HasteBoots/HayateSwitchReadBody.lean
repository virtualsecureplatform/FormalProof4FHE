module
public import FormalProof4FHE.HasteBoots.HayateSwitchReadSteps

@[expose] public section
/-! The adaptive decision tree handles all recursive rounds,
including the empty row draw and the compressed terminal test. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

open HayateGoldSix NativeFields Plan

variable {b : Registry} {H : Hash} {names : Names} {f : Feed} {style : Metadata}
    {s : Cursor} {d : ℕ} {p q : Plan K}

open HayateWide (Reads)

variable {A Y : Type}

namespace Access
variable (I : Access A Y)

variable {I : Access A Y} {r : Route p} {coin : Sampler Response K}

theorem bind_draw {X : Type} {read : Response → Option X} {k : (A → Y) → X → Cursor → Outcome}
    {pre xs : List Frame} (tail : ∀ x, Runnable (fun w => k w x)) :
    Runnable (fun w s => sample (I.hash w) (I.coins w) (Cursor.feed (I.hash w) s pre)
      xs read (k w)) :=
  feed (I := I) pre (draw (I := I) (xs := xs) (read := read) tail)

theorem scalar_steps (d : ℕ) (v : K) (polys : Fin d → Poly2 K)
    {k : (A → Y) → (Fin d → K) → K → Cursor → Outcome}
    (tail : ∀ γ value, Runnable (fun w => k w γ value)) :
    Runnable (fun w s => scalars (I.hash w) (I.coins w) coin d s v polys (k w)) := by
  induction d generalizing v with
  | zero => exact tail _ _
  | succ d ih =>
    simp only [scalars]
    exact bind_draw fun z => ih _ _ fun γ => tail (Fin.cons z γ)

theorem body (r : Route p) (enc : r.Format Goldilocks) (c : Channels Response r)
    (pf : Body r) (fmt : Format p) (i : ℕ) (v : View p) :
    Runnable (fun w => verifyBody (I.api w) (I.coins w) style coin r enc c pf fmt i v) := by
  induction r generalizing i with
  | last =>
    change Runnable (fun w t => verifyBody (I.api w) _ _ _ _ _ _ _ _ _ _ t)
    simp only [verifyBody]
    exact bind_draw fun _ => auth_step fun _ => test _
  | @step p q l tail ih =>
    change Runnable (fun w t => verifyBody (I.api w) _ _ _ _ _ _ _ _ _ _ t)
    simp only [verifyBody]
    exact bind_draw fun _ => bind_draw fun _ => auth_step fun _ =>
      draw fun _ => scalar_steps _ _ _ fun _ _ => ih _ _ _ _ _ _

theorem bind_rows {pre : List Frame} (d : ℕ) (coin : Sampler Response (Fin d → K))
    {k : (A → Y) → (Fin d → K) → Cursor → Outcome}
    (tail : ∀ γ, Runnable (fun w => k w γ)) :
    Runnable (fun w s => rows (I.hash w) (I.coins w) (Cursor.feed (I.hash w) s pre) d coin
      (k w)) := by
  cases d with
  | zero => exact feed pre (feed [request 7 0] (tail Fin.elim0))
  | succ d => exact bind_draw (read := coin.read) (xs := [request 7 (d+1)]) tail

theorem opening (pf : Packet r) (src : Source Response r) (fmt : r.Format Goldilocks) :
    Runnable (fun w => pf.run src fmt (I.api w) (I.coins w)) := by
  unfold Packet.run
  exact draw fun _ => bind_rows _ _ fun _ => body _ _ _ _ _ _ _


end Access


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

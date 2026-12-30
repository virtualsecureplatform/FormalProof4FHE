module
public import FormalProof4FHE.HasteBoots.HayateSwitchUsage
public import FormalProof4FHE.HasteBoots.HayateSwitchPacketRun

@[expose] public section
/-! Determine the exact number of XOF requests on complete runs. Include
the cost of the zero-count initial row frame without assigning an XOF
call to it. -/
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


def bodyCost : {p : Plan K} → Route p → ℕ
  | p,.last _ => 2 + treeCost p
  | p,@Route.step _ _ _ q _ tail => 6 + treeCost p + 2*q.d + bodyCost tail

namespace Usage

variable {api : Backend} {coin : Sampler Response K}

theorem body (r : Route p) (enc : r.Format Goldilocks) (c : Channels Response r)
    (pf : Body r) (fmt : Format p) (i : ℕ) (v : View p) :
    Usage s (verifyBody api f style coin r enc c pf fmt i v s) (bodyCost r) r.cost := by
  induction r generalizing i s with
  | last p =>
    rw [verifyBody,bodyCost,Route.cost,show 2+treeCost p = 1+(1+(treeCost p+0)) by omega]
    apply feed (xs := [fieldFrame 12 (List.ofFn pf.1)]) (m := 1+(treeCost p+0))
    exact sample_step (m := treeCost p+0) (n := 0) fun _ _ =>
      columns (m := 0) fun _ _ => test _
  | @step p q l tail ih =>
    rw [verifyBody,bodyCost,Route.cost,show 6+treeCost p+2*q.d+bodyCost tail =
      1+(1+(1+(1+(treeCost p+(2+(2*q.d+bodyCost tail)))))) by omega,
      show tail.cost + q.d + 3 = 1+(1+(1+(q.d+tail.cost))) by omega]
    let k := 2*q.d+bodyCost tail
    let u := q.d+tail.cost
    apply feed (xs := [⟨8,List.ofFn (style.roots (i+1))⟩])
      (m := 1+(1+(1+(treeCost p+(2+k)))))
    refine sample_step (m := 1+(1+(treeCost p+(2+k)))) (n := 1+(1+u)) fun z t => ?_
    apply feed (xs := [fieldFrame 6 (flatten pf.1)]) (m := 1+(treeCost p+(2+k)))
    refine sample_step (m := treeCost p+(2+k)) (n := 1+u) fun _ _ => ?_
    refine columns (m := 2+k) fun _ _ => ?_
    refine sample_step (m := k) (n := u) fun _ _ => ?_
    exact scalar_steps _ _ _ fun _ _ _ => ih _ _ _ _ _ _

def rowCalls (d : ℕ) := if d = 0 then 0 else 1

theorem initial_rows (d : ℕ) (coin : Sampler Response (Fin d → K))
    {k : (Fin d → K) → Cursor → Outcome} (tail : ∀ γ t, Usage t (k γ t) m n) :
    Usage s (rows H f s d coin k) (1+m) (rowCalls d+n) := by
  cases d with
  | zero =>
    rw [rows,rowCalls,ite_eq_left rfl,zero_add]
    exact feed [request 7 0] (tail _ _)
  | succ d =>
    rw [rows,rowCalls,ite_eq_right (Nat.succ_ne_zero _)]
    exact sample_step tail

def totalDraws (r : Route p) := 1 + rowCalls p.d + r.cost

theorem opening {r : Route p} (pf : Packet r) (src : Source Response r)
    (enc : r.Format Goldilocks) :
    Usage s (pf.run src enc api f s) (3 + bodyCost r) (totalDraws r) := by
  rw [Packet.run,totalDraws,show 3+bodyCost r = 1+(1+(1+bodyCost r)) by omega,Nat.add_assoc 1 (rowCalls p.d)]
  refine sample_step (m := 1+(1+bodyCost r)) (n := rowCalls p.d+r.cost) fun _ _ => ?_
  apply feed (xs := [fieldFrame 6 (flatten pf.answers)]) (m := 1+bodyCost r)
  exact initial_rows _ _ fun _ _ => body _ _ _ _ _ _ _

end Usage

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

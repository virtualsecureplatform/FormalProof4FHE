module
public import FormalProof4FHE.HasteBoots.HayateSwitchStable
public import FormalProof4FHE.HasteBoots.HayateSwitchPacketRun

@[expose] public section
/-! Replay the sparse verifier from its precise list of hash inputs, from
the setup and statement through the last column check. -/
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
variable {api alt : Backend} {G : Hash} {keys : List Bytes} {root : Digest}

variable {r : Route p} {coin : Sampler Response K}


theorem Stable.body (r : Route p) (enc : r.Format Goldilocks) (c : Channels Response r)
    (pf : Body r) (fmt : Format p) (i : ℕ) (v : View p) :
    Stable api.hash alt.hash (verifyBody api f style coin r enc c pf fmt i v)
      (verifyBody alt f style coin r enc c pf fmt i v) := by
  induction r generalizing i with
  | last =>
    change Stable _ _ (fun t => verifyBody _ _ _ _ _ _ _ _ _ _ _ t)
      (fun t => verifyBody _ _ _ _ _ _ _ _ _ _ _ t)
    simp only [verifyBody]
    exact bind_draw fun _ => auth fun _ => endTest _
  | @step p q l tail ih =>
    change Stable _ _ (fun t => verifyBody _ _ _ _ _ _ _ _ _ _ _ t)
      (fun t => verifyBody _ _ _ _ _ _ _ _ _ _ _ t)
    simp only [verifyBody]
    exact bind_draw fun _ => bind_draw fun _ => auth fun _ =>
      draw fun _ => scalar_steps _ _ _ fun _ _ => ih _ _ _ _ _ _

theorem Stable.bind_rows {pre : List Frame} (d : ℕ) (coin : Sampler Response (Fin d → K))
    {k g : (Fin d → K) → Cursor → Outcome} (tail : ∀ γ, Stable H G (k γ) (g γ)) :
    Stable H G (fun s => rows H f (Cursor.feed H s pre) d coin k)
      (fun s => rows G f (Cursor.feed G s pre) d coin g) := by
  cases d with
  | zero => exact feed pre (feed [request 7 0] (tail Fin.elim0))
  | succ d => exact bind_draw (read := coin.read) (xs := [request 7 (d+1)]) tail

theorem Stable.opening (pf : Packet r) (src : Source Response r) (fmt : r.Format Goldilocks) :
    Stable api.hash alt.hash (pf.run src fmt api f) (pf.run src fmt alt f) := by
  unfold Packet.run
  exact draw fun _ => bind_rows _ _ fun _ => body _ _ _ _ _ _ _

variable {rest : SetupTail} {role : Bool}

theorem EqualOn.start {pf : Packet r} (h : EqualOn H G (pf.start H rest role).queries) :
    pf.start G rest role = pf.start H rest role := by
  let key := setupInput role (rest role)
  have log : EqualOn H G (key :: (pf.header (H key)).inputs H) :=
    fun x hx => h x (((chronological_perm _).cons _).mem_iff.mpr hx)
  have seed := log key List.mem_cons_self
  obtain ⟨state,history⟩ := EqualOn.header (st := pf.header (H key)) (H := H)
    (G := G) (fun x hx => log x (List.mem_cons_of_mem _ hx))
  simp only [Packet.start,show G (setupInput role (rest role)) = H key from seed,state,history]
  rfl

theorem Packet.rerun {pf : Packet r} {src : Source Response r} {enc : r.Format Goldilocks}
    (done : pf.verify src enc api f rest role = .done s)
    (same : EqualOn api.hash alt.hash s.queries) :
    pf.verify src enc alt f rest role = .done s := by
  obtain ⟨prev,endEq⟩ := Stable.opening pf src enc (api := api) (alt := alt) (f := f)
    (pf.start api.hash rest role) s done same
  rw [Packet.verify,prev.start]
  exact endEq

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

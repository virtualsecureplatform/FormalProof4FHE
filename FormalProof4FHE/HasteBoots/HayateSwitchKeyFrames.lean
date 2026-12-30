module
public import FormalProof4FHE.HasteBoots.HayateSwitchKeyMerkle

@[expose] public section
/-! Bound each frame using the actual flattened extension values,
including the deduplicated sample and column list used for batching. -/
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

namespace Size
variable {api : Backend} {xs ys : List Bytes} {root : Digest} {rest : SetupTail}


theorem head {r : Route p} (valid : Layout r) : Small p := by
  cases r with
  | last => exact valid
  | step => exact valid.1

def Short (frames : List Frame) := ∀ u ∈ frames, u.data.length ≤ 2^26

theorem fields_ok {v : List K} (label : Byte) (le : v.length ≤ 262144) :
    Short [fieldFrame label v] := by
  intro u hu
  obtain rfl := List.mem_singleton.mp hu
  exact Fits.field_le (w := v.map sextic) (by rwa [List.length_map])

theorem answers_ok (hp : Small p) (v : p.Replies) : Short [fieldFrame 6 (flatten v)] := by
  refine fields_ok _ ?_
  rw [flatten,List.length_ofFn]
  exact (Nat.mul_le_mul hp.2.2.1 hp.2.1).trans (by decide +kernel)

theorem request_ok (label : Byte) (count : ℕ) : Short [request label count] := by
  intro u hu
  obtain rfl := List.mem_singleton.mp hu
  simp only [request,TranscriptFrame.littleEndian_length]
  decide +kernel

theorem batch_ok (hp : Small p) (u : p.State) (ids : p.Draws) : Short (batchFrames u ids) := by
  have field := fields_ok (v := claimValues u ids) 9 (by
    rw [claimValues_length]
    exact (Nat.add_le_add hp.2.2.1 ((picks_card ids).trans hp.2.2.2)).trans (by decide +kernel))
  intro x hx
  rcases List.mem_cons.mp hx with eq|mem
  · exact field _ (List.mem_singleton.mpr eq)
  exact request_ok _ _ _ mem

theorem fed {fs : List Frame} (h : Fits s.queries) (ok : Short fs) :
    Fits (Cursor.feed H s fs).queries := by
  induction fs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    rw [Cursor.feed]
    exact ih (h.add (Fits.cons _ (Fits.chain_le _ _ (ok x List.mem_cons_self)) Fits.nil))
      (fun _ mem => ok _ (List.mem_cons_of_mem _ mem))

def BoundedRun (s : Cursor) (out : Outcome) :=
  ∀ t, Fits s.queries → out = .done t → Fits t.queries

namespace BoundedRun
variable {out : Outcome} {X : Type} {coin : Sampler Response K}

theorem test (cond : Prop) : BoundedRun s (if cond then .done s else .reject) := by
  intro t log ht
  split at ht
  · cases ht; exact log
  contradiction

theorem feed {fs : List Frame} (ok : Short fs)
    (h : BoundedRun (Cursor.feed H s fs) out) : BoundedRun s out :=
  fun _ log ht => h _ (fed log ok) ht

theorem draw {fs : List Frame} {get : Response → Option X} {k : X → Cursor → Outcome}
    (ok : Short fs) (tail : ∀ x t, BoundedRun t (k x t)) :
    BoundedRun s (sample H f s fs get k) := by
  intro t log ht
  unfold sample at ht
  dsimp only at ht
  split at ht
  · contradiction
  · exact tail _ (Cursor.feed H s fs).ask _ (fed (H := H) log ok) ht

theorem columns {fmt : Format p} {op : Sparse} {γ : Fin p.d → K} {ids : p.Draws}
    {k : (p.Col → K) → Cursor → Outcome} (le : fmt.width ≤ 96)
    (tail : ∀ y t, BoundedRun t (k y t)) :
    BoundedRun s (inspectColumns api fmt root op γ ids s k) := by
  intro t log ht
  unfold inspectColumns at ht
  split at ht
  · contradiction
  · rename_i keys auth
    exact tail _ (s.record keys) _ (log.add (Fits.auth le auth)) ht

theorem grouped (d : ℕ) (coin : Sampler Response (Fin d → K))
    {k : (Fin d → K) → Cursor → Outcome}
    (tail : ∀ γ t, BoundedRun t (k γ t)) :
    BoundedRun s (rows H f s d coin k) := by
  cases d with
  | zero => exact feed (request_ok 7 0) (tail _ _)
  | succ d => exact draw (request_ok 7 (d+1)) tail

theorem scalar_steps (d : ℕ) (v : K) (polys : Fin d → Poly2 K)
    {k : (Fin d → K) → K → Cursor → Outcome}
    (tail : ∀ γ value t, BoundedRun t (k γ value t)) :
    BoundedRun s (scalars H f coin d s v polys k) := by
  induction d generalizing v s with
  | zero => exact tail _ _ _
  | succ d ih =>
    rw [scalars]
    refine feed (H := H) (fields_ok (v := [(polys 0).1,(polys 0).2]) 10 ?_) ?_
    · simp only [List.length_cons,List.length_nil]; decide +kernel
    exact draw (request_ok 11 1) fun z t => ih _ _ fun γ => tail (Fin.cons z γ)
end BoundedRun

end Size


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

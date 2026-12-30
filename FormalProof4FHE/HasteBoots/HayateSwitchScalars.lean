module
public import FormalProof4FHE.HasteBoots.HayateSwitchCursor

@[expose] public section
/-! Run the initial grouped row request and each two-word scalar round on
fixed vectors from the proof. Each polynomial is bound before its scalar. -/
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


def rows (H : Hash) (f : Feed) (s : Cursor) :
    (d : ℕ) → Sampler Response (Fin d → K) →
    ((Fin d → K) → Cursor → Outcome) → Outcome
  | 0,_,k => k Fin.elim0 (Cursor.feed H s [request 7 0])
  | d+1,coin,k => sample H f s [request 7 (d+1)] coin.read k

theorem rows_ok (d : ℕ) (coin : Sampler Response (Fin d → K)) (short : d ≤ 3)
    {run : (Fin d → K) → Cursor → Outcome}
    {k : (Fin d → K) → Script Response} {c : ∀ x, Codec Metadata (k x)}
    (h : Report b H names (rows H f s d coin run))
    (tail : ∀ x t, Report b H names (run x t) → Certified b H f names style t (c x)) :
    Certified b H f names style s (firstRows d coin short k c) := by
  cases d with
  | zero =>
    rw [rows] at h
    rw [firstRows]
    exact Certified.before (tail _ _ h)
  | succ d =>
    rw [rows] at h
    rw [firstRows]
    exact Certified.draw (run := run) h (fun x _ => tail x _)

def scalars (H : Hash) (f : Feed) (coin : Sampler Response K) :
    (d : ℕ) → Cursor → K → (Fin d → Poly2 K) →
    ((Fin d → K) → K → Cursor → Outcome) → Outcome
  | 0,s,v,_,k => k Fin.elim0 v s
  | d+1,s,v,polys,k =>
    let poly := polys 0
    let t := Cursor.feed H s [fieldFrame 10 [poly.1,poly.2]]
    sample H f t [request 11 1] coin.read fun z t' =>
      scalars H f coin d t' (advance v poly z) (Fin.tail polys) fun γ => k (Fin.cons z γ)

theorem scalars_ok (coin : Sampler Response K) (d : ℕ) (v : K) (polys : Fin d → Poly2 K)
    {run : (Fin d → K) → K → Cursor → Outcome}
    {k : (Fin d → K) → K → Script Response} {c : ∀ x u, Codec Metadata (k x u)}
    (h : Report b H names (scalars H f coin d s v polys run))
    (tail : ∀ x u t, Report b H names (run x u t) → Certified b H f names style t (c x u)) :
    Certified b H f names style s (roundCode coin d v k c) := by
  induction d generalizing s v with
  | zero =>
    rw [scalars] at h
    rw [roundCode]
    exact tail _ _ _ h
  | succ d ih =>
    rw [scalars] at h
    rw [roundCode]
    refine Certified.send (polys 0) trivial ?_
    refine Certified.draw (run := fun z t =>
      scalars H f coin d t (advance v (polys 0) z) (Fin.tail polys)
        fun γ => run (Fin.cons z γ)) h ?_
    intro x _ pass
    exact ih _ _ pass (fun γ => tail (Fin.cons x γ))

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

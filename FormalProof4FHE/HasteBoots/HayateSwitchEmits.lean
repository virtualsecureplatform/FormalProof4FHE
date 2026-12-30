module
public import FormalProof4FHE.HasteBoots.HayateSwitchSilent

@[expose] public section
/-! Read back transcript labels directly from the log of a completed
verifier run. At an empty row draw the chain still binds tag 7. -/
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
variable {api : Backend} {names' : List Byte} {xs ys : List Bytes} {r t : List Byte}


theorem Trace.feed (h : Trace s.queries r) (xs : List Frame) :
    Trace (Cursor.feed H s xs).queries (r ++ xs.map Frame.tag) := by
  induction xs generalizing s r with
  | nil => simpa [Cursor.feed]
  | cons x xs ih =>
    rw [Cursor.feed,List.map_cons,show r ++ x.tag :: xs.map Frame.tag =
      r ++ [x.tag] ++ xs.map Frame.tag by simp]
    exact ih (h.append (one _ _ _))

def Emits (s : Cursor) (out : Outcome) (r : List Byte) :=
  ∀ u t, Trace s.queries u → out = .done t → Trace t.queries (u ++ r)

namespace Emits

variable {out : Outcome} {X : Type} {coin : Sampler Response K}

theorem test (cond : Prop) : Emits s (if cond then .done s else .reject) [] := by
  intro u t log ht
  split at ht
  · cases ht; simpa
  contradiction

theorem feed (fs : List Frame) (h : Emits (Cursor.feed H s fs) out r) :
    Emits s out (fs.map Frame.tag ++ r) := by
  intro u t log ht
  rw [← List.append_assoc]
  exact h _ t (log.feed fs) ht

theorem draw {fs : List Frame} {get : Response → Option X} {k : X → Cursor → Outcome}
    (tail : ∀ x t, Emits t (k x t) r) :
    Emits s (sample H f s fs get k) (fs.map Frame.tag ++ r) := by
  intro u t log ht
  unfold sample at ht
  dsimp only at ht
  split at ht
  · contradiction
  · rw [← List.append_assoc]
    exact tail _ (Cursor.feed H s fs).ask _ _ (log.feed (H := H) fs) ht

theorem columns {fmt : Format p} {op : Sparse} {root : Digest}
    {γ : Fin p.d → K} {ids : p.Draws} {k : (p.Col → K) → Cursor → Outcome}
    (tail : ∀ y t, Emits t (k y t) r) :
    Emits s (inspectColumns api fmt root op γ ids s k) r := by
  intro u t log ht
  unfold inspectColumns at ht
  split at ht
  · contradiction
  · rename_i keys auth
    have more := log.append (Trace.auth auth)
    rw [List.append_nil] at more
    exact tail _ _ _ _ more ht

theorem grouped (d : ℕ) (coin : Sampler Response (Fin d → K))
    {k : (Fin d → K) → Cursor → Outcome} (tail : ∀ γ t, Emits t (k γ t) r) :
    Emits s (rows H f s d coin k) (7 :: r) := by
  cases d with
  | zero => exact feed [request 7 0] (tail _ _)
  | succ d => exact draw (fs := [request 7 (d+1)]) (r := r) tail

def scalarTags : ℕ → List Byte
  | 0 => []
  | d+1 => 10 :: 11 :: scalarTags d

theorem scalar_steps (d : ℕ) (v : K) (polys : Fin d → Poly2 K)
    {k : (Fin d → K) → K → Cursor → Outcome}
    (tail : ∀ γ value t, Emits t (k γ value t) r) :
    Emits s (scalars H f coin d s v polys k) (scalarTags d ++ r) := by
  induction d generalizing v s with
  | zero => exact tail _ _ _
  | succ d ih =>
    rw [scalars]
    refine feed (H := H) (r := 11 :: (scalarTags d ++ r))
      [fieldFrame 10 [(polys 0).1,(polys 0).2]] ?_
    exact draw (fs := [request 11 1]) (r := scalarTags d ++ r)
      fun z t => ih _ _ fun γ => tail (Fin.cons z γ)

end Emits

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

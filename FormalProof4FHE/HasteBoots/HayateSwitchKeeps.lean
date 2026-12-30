module
public import FormalProof4FHE.HasteBoots.HayateSwitchBody

@[expose] public section
/-! Later verification steps preserve the hash and challenge records of every
earlier step. This argument requires no assumption about the correctness
of any opening or of the final claim. -/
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
variable {api : Backend} {X : Type} {coin : Sampler Response K}


def Keeps (b : Registry) (H : Hash) (names : Names) (s : Cursor) (out : Outcome) :=
  Report b H names out → Backed b H names s

namespace Keeps

theorem sample_step {xs : List Frame} {read : Response → Option X} {k : X → Cursor → Outcome}
    (tail : ∀ x t, Keeps b H names t (k x t)) :
    Keeps b H names s (sample H f s xs read k) := by
  intro h
  unfold sample at h
  dsimp only at h
  split at h
  · exact (Backed.feed (Backed.ask h).1).1
  · exact (Backed.feed (Backed.ask (tail _ _ h)).1).1

theorem feed {xs : List Frame} {t : Outcome}
    (tail : Keeps b H names (Cursor.feed H s xs) t) : Keeps b H names s t :=
  fun pass => (tail pass).feed.1

theorem columns {fmt : Format p} {root : Digest} {op : Sparse}
    {γ : Fin p.d → K} {ids : p.Draws} {k : (p.Col → K) → Cursor → Outcome}
    (tail : ∀ y t, Keeps b api.hash names t (k y t)) :
    Keeps b api.hash names s (inspectColumns api fmt root op γ ids s k) := by
  intro h
  unfold inspectColumns at h
  split at h
  · exact False.elim h
  · exact (Backed.record (tail _ _ h)).1

theorem last (cond : Prop) :
    Keeps b H names s (if cond then .done s else .reject) := by
  split
  · exact fun h => h
  · exact fun h => False.elim h

theorem scalar_steps (d : ℕ) (v : K) (polys : Fin d → Poly2 K)
    {k : (Fin d → K) → K → Cursor → Outcome}
    (tail : ∀ γ value t, Keeps b H names t (k γ value t)) :
    Keeps b H names s (scalars H f coin d s v polys k) := by
  induction d generalizing v s with
  | zero => exact tail _ _ _
  | succ d ih =>
    rw [scalars]
    apply feed (xs := [fieldFrame 10 [(polys 0).1,(polys 0).2]])
    exact sample_step fun z t => ih _ _ fun γ => tail (Fin.cons z γ)

theorem body (r : Route p) (enc : r.Format Goldilocks) (c : Channels Response r)
    (pf : Body r) (fmt : Format p) (i : ℕ) (v : View p) :
    Keeps b api.hash names s (verifyBody api f style coin r enc c pf fmt i v s) := by
  induction r generalizing i s with
  | last =>
    rw [verifyBody]
    apply feed (xs := [fieldFrame 12 (List.ofFn pf.1)])
    exact sample_step fun _ _ => columns fun _ _ => last _
  | @step p q l tail ih =>
    rw [verifyBody]
    apply feed (xs := [⟨8,List.ofFn (style.roots (i+1))⟩])
    refine sample_step fun z t => feed (xs := [fieldFrame 6 (flatten pf.1)]) ?_
    exact sample_step fun _ _ => columns fun _ _ => sample_step fun _ _ =>
      scalar_steps _ _ _ fun _ _ _ => ih _ _ _ _ _ _

end Keeps

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

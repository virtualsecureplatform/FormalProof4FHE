module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrames
public import FormalProof4FHE.HasteBoots.HayateSwitchScript

@[expose] public section
/-! Transcript frames for the grouped row challenge, the individual sumcheck
scalars and batch draws. Empty row draws advance the chain without
consuming a challenge. -/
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

open HayateGoldSix NativeFields

variable {S : Type} {d t : ℕ} {p : Plan K}
variable {Y : Type} [Fintype Y]

def claimValues (u : p.State) (ids : p.Draws) :=
  List.ofFn u.r ++ ((picks ids).sort (· ≤ ·)).map u.y

theorem claimValues_length (u : p.State) (ids : p.Draws) :
    (claimValues u ids).length = p.t + (picks ids).card := by simp [claimValues]

def batchFrames (u : p.State) (ids : p.Draws) : List Frame :=
  let vs := claimValues u ids
  [fieldFrame 9 vs,request 5 (1 + vs.length)]

theorem batch_count (u : p.State) (ids : p.Draws) : calls (batchFrames u ids) = 1 := rfl

def Codec.before {p : Script Y} (pre : List Frame) (quiet : calls pre = 0) (c : Codec S p) :
    Codec S p where
  frames s t := pre ++ c.frames s t
  valid := c.valid
  count s t := by rw [calls_append,quiet,zero_add,c.count]
  recover f s t u v ht hv eq ct cv :=
    c.recover (fun l => f (pre ++ l)) s t u v ht hv (List.append_cancel_left eq) ct cv


theorem nonempty_rows (d : ℕ) (cap : d+1 ≤ 3) : calls [request 7 (d+1)] = 1 := by
  have : d ≤ 2 := by omega
  interval_cases d <;> decide +kernel

def firstRows : (d : ℕ) → (s : Sampler Y (Fin d → K)) → (h : d ≤ 3) →
    (k : (Fin d → K) → Script Y) → (∀ γ, Codec S (k γ)) → Codec S (initial d s h k)
  | 0,_,_,_,c => Codec.before [request 7 0] rfl (c Fin.elim0)
  | d+1,_,h,_,c => Codec.draw [request 7 (d+1)] (nonempty_rows d h) c

def roundCode (s : Sampler Y K) : (d : ℕ) → (v : K) →
    (k : (Fin d → K) → K → Script Y) → (∀ γ w, Codec S (k γ w)) →
    Codec S (rounds s d v k)
  | 0,v,_,c => c Fin.elim0 v
  | d+1,v,k,c => Codec.send quadratic fun poly =>
    Codec.draw [request 11 1] rfl fun z =>
      roundCode s d (advance v poly z) (fun γ => k (Fin.cons z γ))
        (fun γ => c (Fin.cons z γ))
end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

module
public import FormalProof4FHE.HasteBoots.WhirMultiBound
public import FormalProof4FHE.HasteBoots.WhirMultiPrice

@[expose] public section
/-! Work measured on the adversary side, with a separate verifier envelope.
Each submission, even a rejection, counts once. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiSender
open InputIndexedOracle MeasureTheory
open WhirMultiGame (Play Wins)
open WhirMultiBound (event ranked)
open WhirMultiPrice (Room price volume)
open WhirHonestStreamPrice (cap)
open WhirHonestStreamProfile (Profile)
noncomputable section

variable (r : Profile) (parse : Input → Option WhirPbsCase.Request) (s : Play)

def sender (W : ℕ) (q _v n : ℕ) := q + 256 * n ≤ W

/-- The budget charges 256 units per submission, even when the request
is malformed. The envelope V covers all verifier commands plus one replay. -/
theorem envelope (size : r.n ≤ 2^22) (W V : ℕ) (hi : W ≤ 2^128)
    (room : Room W V) :
    law (event r parse s (fun q v n => sender W q v n ∧ v + cap ≤ V)) ≤
      ((W-1 : ℕ) : ENNReal) / 2^128 := by
  rcases Set.eq_empty_or_nonempty (event r parse s
    (fun q v n => sender W q v n ∧ v + cap ≤ V)) with empty|⟨w,q,v,n,h,paid,le⟩
  · rw [empty,measure_empty];exact zero_le
  have pos := (WhirMultiGame.counts r parse w h).1
  unfold sender at paid
  have eq : W + V - cap + cap = W + V := by omega
  refine (ranked r parse s size (W + V - cap) W ?_ _ ?_).trans ?_
  · have top := room.2.1
    omega
  · rintro i j k hk _ ⟨pay,lim⟩
    unfold sender at pay
    omega
  · rw [eq]
    exact price W V (by omega) room

def bounded (W : ℕ) (q v n : ℕ) := sender W q v n ∧ n ≤ 2^38

theorem online (size : r.n ≤ 2^22) (W : ℕ) (hi : W ≤ 2^128) :
    law (event r parse s (bounded W)) ≤ ((W-1 : ℕ) : ENNReal) / 2^128 := by
  let V := min (2^40 * W) (2^85)
  refine (measure_mono ?_).trans (envelope r parse s size W V hi
    (volume W V (min_le_left ..) (min_le_right ..)))
  rintro w ⟨q,v,n,h,paid,num⟩
  refine ⟨q,v,n,h,paid,?_⟩
  obtain ⟨pos,le⟩ := WhirMultiGame.counts r parse w h
  unfold V
  unfold sender at paid
  unfold cap at *
  omega

end
end FormalProof4FHE.HasteBoots.WhirMultiSender

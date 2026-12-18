module
public import FormalProof4FHE.HasteBoots.WhirMultiSecurity

@[expose] public section
/-! With actual verification work there is no need to charge any payload.
A single unit per submission leaves the setup allowance. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiService
open InputIndexedOracle MeasureTheory
open WhirMultiCompose (Valid Down)
open WhirMultiGame (Wins)
open WhirHonestAdaptivePlan (cost)
open WhirMultiFeedback (check)
open WhirHonestWorkVerifier (log)
open WhirHonestStreamProfile (Profile)
open WhirHonestStreamDesign (Request)
open WhirHonestParentChecked (accepted verify decodeAccepted)
open WhirHonestQueryRank (inputs)
open WhirHonestWorkFocus (relevant)
open scoped Classical
noncomputable section

variable (r : Profile) (parse : Input → Option WhirPbsCase.Request) (w : World)

theorem active (a : Request) (ok : accepted r parse 9 a w) : 0 < cost (check r parse a) w := by
  obtain ⟨z,done⟩ := ok
  rw [WhirPrefixCongruence.done] at done
  change 0 < (log _ w).length
  rw [WhirMultiFeedback.transcript,List.take_of_length_le
    (show (log (verify r parse 9 a) w).length ≤ _ from done.1)]
  obtain ⟨b,v,_,first,_⟩ := decodeAccepted r parse 9 a w ⟨z,by rw [WhirPrefixCongruence.done];exact done⟩
  unfold verify
  rw [WhirHonestWorkVerifier.append,List.length_append]
  obtain ⟨l,m,eq,_,x,hx,_⟩ := WhirHonestWorkGate.first w 106 r 9 a (b,v) first
  rw [eq,List.length_append]
  have pos := Finset.card_pos.mpr ⟨x,hx⟩
  have le : (inputs (relevant 106) l).card ≤ l.length :=
    (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _))
  omega

theorem positive {s : WhirMultiGame.Play} {q v n : ℕ} (hit : Wins r parse w s q v n) :
    0 < v := by
  induction hit with
  | query _ ih => exact ih
  | submit _ _ _ ih => omega
  | win ok _ => exact active r parse w _ ok

def work (W q v n : ℕ) := q + v + n ≤ W

theorem down (W : ℕ) : Down (work W) :=
  fun _ _ _ _ le h => (Nat.add_le_add_right (Nat.add_le_add_right le _) _).trans h

theorem valid (W : ℕ) : Valid W (work W) := by
  intro profile read s size
  rcases Set.eq_empty_or_nonempty (WhirMultiBound.event profile read s (work W)) with empty|⟨z,q,v,n,hit,paid⟩
  · rw [empty,measure_empty];exact zero_le
  have pos := (WhirMultiGame.counts profile read z hit).1
  have live := positive profile read z hit
  unfold work at paid
  refine (measure_mono ?_).trans (WhirMultiBound.total profile read s size (W-1) (by omega))
  rintro u ⟨i,j,k,h,le⟩
  have hk := (WhirMultiGame.counts profile read u h).1
  unfold work at le
  exact ⟨i,j,k,h,by omega⟩

end
end FormalProof4FHE.HasteBoots.WhirMultiService

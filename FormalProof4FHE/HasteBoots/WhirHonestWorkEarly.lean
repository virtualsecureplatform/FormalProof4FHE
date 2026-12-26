module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkGate
public import FormalProof4FHE.HasteBoots.WhirHonestWorkWeighted

@[expose] public section
/-! Transfer the successful early block to every subsequent stopped history. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkEarly
open InputIndexedOracle NativeTranscript
open WhirHonestWorkFirst (Early extendLog prepend)
open WhirHonestWorkVerifier (log append replay counts)
open WhirHonestWorkPrior (win prior)
open WhirHonestWorkFocus (time relevant count)
open WhirHonestWorkChecked (joint Counted)
open WhirHonestQueryRank (inputs)
open WhirSharedMachine (history)
open WhirHonestParentChecked (decodeAccepted accepted verify)
open WhirHonestAdaptivePlan (cost value)
open WhirHonestStreamProfile (Profile)
open WhirHonestStreamDesign (Request)
open OracleProgram (Program)
open scoped Classical
noncomputable section

theorem subset (t i : ℕ) (l : List Observation) :
    inputs (relevant t) (l.take i) ⊆ inputs (relevant t) l := by
  intro x hx
  simp only [inputs,Finset.mem_filter,List.mem_toFinset,WhirMerkleCache.keys,
    List.mem_filterMap] at hx ⊢
  obtain ⟨⟨o,mem,eq⟩,ok⟩ := hx
  exact ⟨⟨o,List.mem_of_mem_take mem,eq⟩,ok⟩

theorem transfer (t i n : ℕ) (w : World) (l : List Observation)
    (h : Early w t l n) (le : n ≤ (inputs (relevant t) (l.take i)).card) :
    win t (l.take i) w := by
  obtain ⟨a,b,rfl,ha,x,hx,ok⟩ := h
  refine ⟨x,?_,ok⟩
  rcases le_total i a.length with before|after
  · rw [List.take_append_of_le_length before] at le ⊢
    rw [Finset.eq_of_subset_of_card_le (subset t i a) (ha.trans le)]
    exact hx
  · apply subset t a.length
    rw [List.take_take,min_eq_left after,List.take_append_of_le_length le_rfl,List.take_length]
    exact hx

variable (r : Profile) (parse : Input → Option WhirPbsCase.Request) (fuel : ℕ)
    {X : Type} (p : Program X) (route : X → Request) (w : World)
    (Q q : ℕ) (small : cost p w ≤ Q) (ok : accepted r parse fuel (route (value p w)) w)

include small ok in
theorem early (fallback : WhirHonestParentRegistry.Entry r) (t : ℕ) :
    Early w t (log (joint r parse fuel p route q fallback) w) (Q+5) := by
  rw [replay r parse fuel p route w ok fallback q]
  apply prepend
  · exact (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans
      ((List.length_filterMap_le _ _).trans small))
  obtain ⟨a,v,_,first,_⟩ := decodeAccepted r parse fuel _ w ok
  unfold verify
  rw [append]
  exact extendLog _ _ _ _ (WhirHonestWorkGate.first w t r fuel _ (a,v) first)

include small ok in
theorem counted (lo : 1 ≤ Q) (hi : Q ≤ 71) :
    Counted r parse fuel p route q (Q + 5) w := by
  intro fallback
  let step := WhirRepresentative.step r.k
  let s := joint r parse fuel p route q fallback
  have aux (t : ℕ) (mem : t ∈ [106,78,47,34]) :
      WhirHonestWorkWeighted.Within step s q t (Q+5) w := by
    have le := counts r parse fuel p route w Q 71 q small ok
      (WhirHonestWorkLimit.limited w r parse fuel _) fallback t mem
    refine Or.inr ⟨by omega,by omega,le,?_⟩
    intro j late _ lt
    have stop := (Nat.find_spec (WhirMerkleCache.exists_cut step s
      (WhirHonestQueryRank.stop step (relevant t) j) q w)).resolve_left lt.ne
    let i := time step s q t j w
    have eq : (inputs (relevant t) (history step i s w).2).card = j := stop.1
    refine ⟨lt,?_⟩
    change win t (history step i s w).2 w
    have logEq : (history step i s w).2 = (log s w).take i := by
      unfold step WhirRepresentative.step history
      rw [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data _ _ _).1]
      rfl
    rw [logEq] at eq ⊢
    exact transfer _ _ _ _ _ (early r parse fuel p route w Q q small ok fallback t)
      (late.trans_eq eq.symm)
  exact ⟨aux 106 (by decide),aux 78 (by decide),aux 47 (by decide),aux 34 (by decide)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkEarly

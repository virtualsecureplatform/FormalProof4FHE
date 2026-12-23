import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutReserve

/-! # A circuit testing local consistency at a fixed translation assignment -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}


variable (Q : Questions k n) (u : Centers k m) (p : Fin m → Bool) (F : System k → Bool)

theorem reserve_update (a : AnswerSlots n d) (j : Fin (d+1)) (i : Fin n) (v : Bool) :
    reserveSlot (Function.update a j (some (i,v))) =
      Function.update (reserveSlot a) j.succ (some (i.succ,v)) := by
  funext r
  cases r using Fin.cases with
  | zero => rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j))]; rfl
  | succ r =>
    by_cases h : r = j
    · subst r; simp [reserveSlot]
    simp [reserveSlot,Function.update,h]

noncomputable def prefixTest (d : ℕ) (X : System k) :=
  !(caseRound k (questionCases k (prefixQuestions k Q u p) F (d+1))
    (slotCount (n+1) (d+1)) (slotIndex _ _ (some (reserveSlot (fun _ ↦ none)))) X)

theorem prefix_test_safe (d : ℕ) : prefixSafe k u p F (prefixTest k Q u p F d) := by
  intro X t ht hf
  simp only [prefixTest,Bool.not_eq_true',Bool.eq_false_iff]
  intro he
  apply exclusion_sound k _ X t hf ((saturated_cases k _ X _).mp he)
  simp only [questionCases,Equiv.symm_apply_apply,slotHolds,reserved_iff]
  exact ⟨ht,by simp [answers]⟩

theorem prefix_test_gates (L : Polynomial ℕ) (h : n = L.eval k) (d : ℕ) :
    Builds (systemWires k) {prefixTest k Q u p F d} ((strategyCost (L+1) (d+1)).eval k) := by
  let C := questionCases k (prefixQuestions k Q u p) F (d+1)
  let i := slotIndex (n+1) (d+1) (some (reserveSlot (fun _ ↦ none)))
  have he : slotCount (n+1) (d+1) = (((L+1)*2+1)^(d+1+1)+1).eval k := by
    simp [slotCount,h]
  unfold strategyCost closureCost
  rw [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_mul,← he,Polynomial.eval_add,
    Polynomial.eval_one]
  exact (round_gates k C _).series (.gate (Set.mem_range_self i)
    (Set.mem_range_self i) (fun a _ ↦ !a))

theorem prefix_strategy (X : System k) (h : prefixTest k Q u p F d X = true) :
    prefixStrategy k Q u p F X d := by
  let T := prefixQuestions k Q u p
  refine ⟨{a | liveAnswer k T F X (reserveSlot a)},?_,?_,?_,?_,?_⟩
  · simp only [prefixTest,Bool.not_eq_true',Bool.eq_false_iff] at h
    exact (saturated_cases k _ X _).not.mp h
  · intro a ha
    obtain ⟨Y₁,t,ht,he⟩ := live_witness k T F X ha
    exact ⟨Y₁,t,ht,(reserved_iff k Q u p a Y₁ t).mp he⟩
  · intro a ha j i v hv hj
    have he := live_visible k T F X ha j.succ i.succ v
      (by simpa [T,prefixQuestions] using hv) (by simp [reserveSlot,hj])
    simpa [T,prefixQuestions] using he
  · intro a ha j i
    obtain ⟨v,hv⟩ := live_extend k T F X ha j.succ i.succ
    refine ⟨v,?_⟩
    change liveAnswer k T F X _
    rw [reserve_update]
    exact hv
  intro a ha b c hs
  apply live_split k T F X ha
  intro Y₁ t ht he
  obtain ⟨hp,hw⟩ := (reserved_iff k Q u p a Y₁ t).mp he
  simp only [T,reserved_iff,hp,true_and]
  exact hs Y₁ t ht hp hw

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

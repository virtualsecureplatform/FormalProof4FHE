module
public import FormalProof4FHE.HasteBoots.WhirHonestJointOod

@[expose] public section
/-! Price the four fold checks on a log before specifying which circuit ran. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFoldTests
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirForkExecution (Passed)
open WhirProofLoop (Word execute challenges)
open WhirNonceLocator (Locator Correct constant)
open WhirDynamicSchedule (loc1 loc2 loc3)
open WhirOodBinding (Auxiliary Config)
open WhirKeyCache (Selectors Decoded)
open WhirCausalFold (Fits Recovers)
open WhirMultiProof (Cache Collision)
open WhirSharedMachine (history)
open WhirMerkleCache (cache)
noncomputable section

variable {S R : Type} {b k d t g N : ℕ} (pr ctx : Digest) (sel : Selectors)

def test (cfg : Config b k d t g) (round : ℕ) (loc : Locator N)
    (offset : ℕ) (get : Decoded → K → Word b k) (log : List Observation) (c : Cache) (u : World) :=
  ∀ fuel msg pre sigma out word,
    Passed u log (execute pr round fuel k msg 0 pre sigma) out →
    Correct loc pre →
    Fits pr ctx sel round loc offset get c u pre word →
    Recovers cfg word (challenges out)

variable (step : S → OracleMachine.Command S R) (s : S) (q : ℕ) (l off : ℕ)

def tests (a : Auxiliary S R q g) (log : List Observation) (c : Cache) (u : World) :=
  ¬ Collision c ∧ u ∉ WhirTotalView.bad ∧
  test pr ctx sel a.first.toConfig 0 (constant l) off (fun v => v.base) log c u ∧
  test pr ctx sel a.second.toConfig 1 (loc1 pr l) off (fun v _ => v.first) log c u ∧
  test pr ctx sel a.third.toConfig 2 (loc2 pr l) off (fun v _ => v.second) log c u ∧
  test pr ctx sel a.last 3 (loc3 pr l) off (fun v _ => v.third) log c u

theorem same (a b : WhirFinalPath.Setup S R q g) (eq : a.w = b.w)
    (log : List Observation) (c : Cache) (u : World) :
    tests pr ctx sel q l off (WhirFinalPath.Setup.build q a) log c u =
      tests pr ctx sel q l off (WhirFinalPath.Setup.build q b) log c u := by
  cases a
  cases b
  cases eq
  rfl

theorem bound (cfg : Auxiliary S R q g) (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ 1 / 2^140 ∧
      ∀ u ∉ exc, tests pr ctx sel q l off cfg (history step q s u).2 (cache step s q u) u := by
  obtain ⟨e0,b0,h0⟩ := WhirCausalFold.block pr ctx sel step s q
    cfg.first.toConfig 0 (constant l) off (fun v => v.base)
  obtain ⟨e1,b1,h1⟩ := WhirCausalFold.block pr ctx sel step s q
    cfg.second.toConfig 1 (loc1 pr l) off (fun v _ => v.first)
  obtain ⟨e2,b2,h2⟩ := WhirCausalFold.block pr ctx sel step s q
    cfg.third.toConfig 2 (loc2 pr l) off (fun v _ => v.second)
  obtain ⟨e3,b3,h3⟩ := WhirCausalFold.block pr ctx sel step s q
    cfg.last 3 (loc3 pr l) off (fun v _ => v.third)
  let stale := {u | ¬ WhirKeyCache.Stable step s q pr ctx sel u}
  let clash := {u | Collision (cache step s q u)}
  have hc : law clash ≤ 1 / 2^370 := (WhirFirstCache.collision step s q).trans
    ((WhirFirstCache.smaller q).trans
      ((le_mul_of_one_le_left bot_le (by norm_num : (1 : ENNReal) ≤ 9)).trans
        (WhirKeyCache.numeric q hq)))
  have sc : law (stale ∪ clash) ≤ 1 / 2^369 := by
    refine (measure_union_le _ _).trans ((add_le_add
      (WhirKeyCache.stability step s q pr ctx sel hq) hc).trans (le_of_eq ?_))
    rw [← ENNReal.add_div,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
      (by positivity) (by finiteness),one_add_one_eq_two,← pow_succ,mul_one]
  refine ⟨(stale ∪ clash) ∪ (WhirTotalView.bad ∪ ((e0 ∪ e1) ∪ (e2 ∪ e3))),?_,?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add sc ((measure_union_le _ _).trans
      (add_le_add WhirTotalView.null.le ((measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add b0 b1))
          ((measure_union_le _ _).trans (add_le_add b2 b3))))))).trans ?_)
    apply le_trans _ (WhirCausalMachine.numeric q hq)
    unfold WhirCausalMachine.loss
    exact le_of_eq (by ring)
  intro u out
  simp only [stale,clash,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at out
  obtain ⟨⟨stable,clean⟩,good,⟨n0,n1⟩,n2,n3⟩ := out
  exact ⟨clean,good,h0 u n0 stable good,h1 u n1 stable good,
    h2 u n2 stable good,h3 u n3 stable good⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestFoldTests

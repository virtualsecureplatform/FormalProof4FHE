module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamFrontPass
import all FormalProof4FHE.HasteBoots.WhirHonestShortHistory
import all FormalProof4FHE.HasteBoots.WhirHonestWindowOutput
import all FormalProof4FHE.HasteBoots.WhirHonestInstalledRisk
import all FormalProof4FHE.HasteBoots.WhirHonestOuterRisk
import all FormalProof4FHE.HasteBoots.WhirHonestWideOutput

@[expose] public section
/-! Reserve preparation work on the observed run and charge a long collector on the joint prefix. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamFrontBudget
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestQueryState (State collectState decode)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirLifetimeSearch (path)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (program)
open WhirHonestAdaptiveWire (select)
open WhirRepresentative (step)
open WhirSharedMachine (history)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNonceScope (Guarded Early)
open WhirHonestWireTrees (Good)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    {X : Type} (p : Program X) (f : X → Roots → Fields u.base.index u.base.k)
    (i : X → Bool)
    (hl : 0 < u.base.gl) (hr : 0 < u.base.gr)

open WhirHonestStreamFront

open WhirHonestStreamFrontPass (pass)
open WhirHonestShortHistory (count)
open WhirHonestWideInstalled (allowance)
open WhirHonestShortScalar (Bound bindCost pureCost)
open WhirHonestWidePrice (ceiling)
open WhirSharedMachine (seen)

private theorem extend {A : Type} (w : World) (pr : Digest) (a : Program A) (n m : ℕ)
    (ok : Bound pr 8 w a n) (le : n ≤ m) : Bound pr 8 w a m := by
  rcases ok with short | ⟨b,c,t,z,eq,small,h,g⟩
  · exact .inl (short.trans le)
  · exact .inr ⟨b,c,t,z,eq,small.trans le,h,g⟩

private theorem branchCost (x : X) (w : World) :
    Bound u.base.d 8 w (branch u recipes space aux l f i x) (allowance u l 8) := by
  unfold branch
  split
  · unfold allowance count WhirHonestInstalledState.pre
    rw [Nat.add_assoc,Nat.add_comm (WhirHonestFourRoots.budget l)]
    apply WhirHonestShortHistory.lastPair w 8 _ _ _
      (WhirHonestShortHistory.record l w u recipes space aux (f x) 8 (by decide))
    intro t
    unfold WhirHonestInstalledPacket.commit WhirHonestInstalledPacket.roots
    exact (WhirHonestInstalledRoots.exactRun _ _ _ _ _ _ w).2
  · exact extend w _ _ _ _
      (WhirHonestShortHistory.collector l w u recipes space aux (f x) 8 (by decide))
      (Nat.le_add_right _ _)

theorem costed (w : World) :
    Bound u.base.d 8 w (front u recipes space aux l p f i) (cost p w + allowance u l 8) := by
  unfold front WhirHonestPhaseReplay.collect
  apply bindCost _ _ _ (.inl le_rfl)
  intro x
  rw [← Nat.add_zero (allowance u l 8)]
  exact bindCost _ _ _ (branchCost u recipes space aux l f i x w) (fun _ => pureCost ..)

private theorem search {A : Type} (pr : Digest) (a : Program A) :
    ∃ e : Set World, law e ≤ 1 / 2^105 ∧ ∀ w ∉ e, ∀ n ≤ ceiling,
      Bound pr 8 w a n → cost a w ≤ n := by
  refine ⟨_,(WhirHonestScalarSearch.search OracleProgramMachine.step a pr 8 ceiling).trans ?_,?_⟩
  · have le : (ceiling : ENNReal) ≤ 2^49 := by exact_mod_cast (by decide : ceiling ≤ 2^49)
    refine (mul_le_mul' le WhirHonestShortReserve.eight).trans ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num
  intro w out n hn bound
  rcases bound with ok | ⟨b,c,t,z,eq,small,h,g⟩
  · exact ok
  exfalso
  refine out ⟨t,z,?_,g⟩
  unfold seen history
  rw [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data _ _ _).1,eq]
  rw [List.take_append,List.take_of_length_le (small.trans hn)]
  simp [List.any_append,h]

theorem dimensions (w : World) (ok : pass u recipes space aux l p f i w) :
    0 < u.base.gl ∧ 0 < u.base.gr ∧ WhirHonestWindowStages.Routes u ∧
    u.base.budget * u.base.n ≤ 2^140 ∧ 2^42 + allowance u l 8 + u.base.budget ≤ ceiling := by
  let y := answer (front u recipes space aux l p f i) w
  let z := job u recipes space f y
  have yes := WhirHonestInstalledRisk.passed u z y.2.2 w ok
  have pos := WhirHonestOuterRisk.positive u z y.2.2 w yes
  have sizes := WhirHonestWideOutput.selected u z y.2.2 w yes
  have test := WhirHonestWindowOutput.check (compiled (WhirHonestQueryState.finish u z y.2.2)) w ok
  rw [WhirHonestQueryState.static_guard] at test
  obtain ⟨limit,hn,_⟩ := (WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
    u.base.budget u.base.n).mp test
  obtain ⟨ab,right⟩ := Bool.and_eq_true_iff.mp test
  refine ⟨pos.1,pos.2,⟨(Bool.and_eq_true_iff.mp ab).2,right⟩,hn,?_⟩
  unfold allowance ceiling
  rw [WhirHonestShortRelease.formula]
  have := WhirHonestWideInstalled.extra_le l
  have roots := WhirHonestWideDimensions.roots l
  have requests := WhirHonestWideLookup.requests_le u
  omega

def fitsBudget (w : World) := cost p w + allowance u l 8 + u.base.budget ≤ ceiling

theorem shortAt (q : ℕ) (hq : q ≤ ceiling) :
    ∃ e : Set World, law e ≤ 1 / 2^105 ∧ ∀ w ∉ e, cost p w + allowance u l 8 + u.base.budget ≤ q →
      cost (front u recipes space aux l p f i) w + u.base.budget ≤ q := by
  obtain ⟨e,sz,ok⟩ := search u.base.d (front u recipes space aux l p f i)
  refine ⟨e,sz,?_⟩
  intro w out enough
  exact (Nat.add_le_add_right (ok w out _ ((Nat.le_add_right _ _).trans (enough.trans hq))
    (costed u recipes space aux l p f i w)) _).trans enough

theorem short :
    ∃ e : Set World, law e ≤ 1 / 2^105 ∧ ∀ w ∉ e, fitsBudget u l p w →
      cost (front u recipes space aux l p f i) w + u.base.budget ≤ ceiling :=
  shortAt u recipes space aux l p f i ceiling le_rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamFrontBudget

module
public import FormalProof4FHE.HasteBoots.WhirHonestShortHistory
public import FormalProof4FHE.HasteBoots.WhirHonestShortReserve

@[expose] public section
/-! Soundness of the original outer verifier under a fuel-independent collection allowance. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestShortRelease
open MeasureTheory
open WhirHonestWireRun (Matched)
open WhirHonestQueryRule (verifier)
open WhirHonestWireIndex (changeFixed room)

open WhirHonestAdaptivePlan (value)
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestAdaptivePlan (cost)
open WhirHonestQueryState (collectState)

open WhirHonestMeasuredRelease (Reported)
open WhirHonestSelectedVerifier (incorrect)
open WhirHonestRuleRisk (violation)

open WhirHonestPrimaryRun (FitsAt transfer)
open WhirHonestPrimaryRelease (Pass preflight overrun)
open WhirHonestShortHistory (count)
open WhirHonestAdaptiveWire (select)

def draws (s : WhirLookupRegistration.Setup) :=
  2 * WhirLookupLayout.count s.keys + WhirHonestLookupCost.draws (s := s) (List.finRange s.layers)

def requests := draws u.base.br + draws u.base.ks + u.base.rl + u.base.rr + 14

theorem formula (cut : ℕ) :
    count l u cut = 2 * WhirHonestFourRoots.budget l + 14 + requests u * (cut + 3) := by
  unfold count WhirHonestJointHistory.limit WhirHonestProducerCost.budget
    WhirHonestProducerCost.cap requests draws
  ring

def fits := count l u (min u.base.fuel 8) + u.base.budget ≤ 2^46

theorem previous (old : WhirHonestOuterTransfer.limit u l ≤ 2^46) : fits u l := by
  change count l u u.base.fuel + u.base.budget ≤ 2^46 at old
  unfold fits
  rw [formula] at old ⊢
  refine le_trans ?_ old
  gcongr
  exact min_le_left _ _

theorem dimensions (h : 2 * WhirHonestFourRoots.budget l + 14 + requests u * 11 +
    u.base.budget ≤ 2^46) : fits u l := by
  unfold fits
  rw [formula]
  refine le_trans ?_ h
  have enough : min u.base.fuel 8 + 3 ≤ 11 := by omega
  gcongr

theorem residual (h : fits u l) :
    law (overrun u recipes space aux l fields) ≤ 1 / 2^108 := by
  unfold fits at h
  rcases le_total 8 u.base.fuel with large|small
  case inr =>
    rw [min_eq_left small] at h
    have empty : overrun u recipes space aux l fields = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro v bad
      exact bad.2 (WhirHonestPrimaryRelease.staticPass u recipes space aux l fields h v bad.1).2
    rw [empty,measure_empty]
    exact bot_le
  rw [min_eq_right large] at h
  refine (measure_mono ?_).trans ((WhirHonestShortHistory.overrun l u recipes space aux fields 8
    (by decide)).trans (WhirHonestShortReserve.tail _ ((Nat.le_add_right _ _).trans h)))
  intro w bad
  have late := (WhirHonestPrimaryRelease.smaller u recipes space aux l fields bad).2
  change 2^46 < cost (collectState u recipes space aux l fields) w + u.base.budget at late
  change count l u 8 < cost (collectState u recipes space aux l fields) w
  omega

theorem reports (h : fits u l) :
    law {w | value (verifier u recipes space aux l fields) w ≠ none ∧
      ¬ Reported u recipes space aux l fields w} ≤ 1 / 2^80 := by
  obtain ⟨e,price,good⟩ := WhirHonestPrimaryRelease.unrounded u recipes space aux l fields
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add price (residual u recipes space aux l fields h)).trans
      (WhirHonestShortReserve.reports _ le_rfl)))
  rintro w ⟨ok,bad⟩
  by_cases small : FitsAt u recipes space aux l fields (2^46) w
  · exact .inl (by by_contra out; exact bad (good w out ⟨ok,small⟩))
  · exact .inr ⟨ok,small⟩

private theorem correct (hl : 0 < u.base.gl) (hr : 0 < u.base.gr)
    (b : ℕ) (hq : u.base.budget = 2^46) (hn : b * u.base.n ≤ 2^140) :
    ∃ e : Set World, law e + 1 / 2^108 ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      WhirHonestWindowMatched.Fits u recipes space aux l fields hl hr b w →
      Matched u recipes space aux l fields hl hr w → ¬ incorrect u := by
  let _ := u.base.nz
  let pre := collectState u recipes space aux l fields
  let choose := select u recipes space fields hl hr
  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveOpening.machineWindow u.base.pow18 u.base.d u.base.ctx
    u.base.budget pre choose b (WhirHonestNonceState.guarded u recipes space aux l fields) hq.le
  refine ⟨e,(add_le_add se le_rfl).trans ?_,?_⟩
  · rw [hq]
    exact WhirHonestShortReserve.output u.base.pow18 b u.base.n hn
  rintro w out fit ⟨⟨a,p,o⟩,_,hit⟩ bad
  obtain ⟨⟨_,ext,_,_,zero,gates⟩,_⟩ := he w out fit a p o hit
  exact bad (WhirPbsRelation.correct (a := ext.base 0) (g := ext.base 3) ⟨zero,gates⟩
    (WhirHonestAdaptiveOutput.installed u recipes space fields hl hr
      (WhirGroundQueries.answer pre w) a))


theorem output (h : fits u l) :
    law (violation u recipes space aux l fields) ≤ 1 / 2^81 := by
  by_cases yes : ∃ w, Pass u recipes space aux l fields w
  · obtain ⟨w,ok⟩ := yes
    obtain ⟨hl,hr⟩ := WhirHonestOuterRisk.groups u recipes space aux l fields w ok.1
    have guard := preflight u recipes space aux l fields w ok
    obtain ⟨le,hn,_⟩ := (WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
      u.base.budget u.base.n).mp guard
    obtain ⟨e,se,he⟩ := correct (changeFixed (2^46) u)
      recipes (room (2^46) u recipes space) aux l fields hl hr u.base.budget rfl hn
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans
      ((add_le_add le_rfl (residual u recipes space aux l fields h)).trans se))
    rintro v ⟨bad,okv⟩
    by_cases small : FitsAt u recipes space aux l fields (2^46) v
    · left
      obtain ⟨_,fit,matched⟩ := transfer u recipes space aux l fields hl hr _ le v small okv
      by_contra out
      exact he v out fit matched bad
    · exact .inr ⟨okv,small⟩
  · refine (measure_mono ?_).trans ((residual u recipes space aux l fields h).trans ?_)
    · exact fun v bad => ⟨bad.2,fun small => yes ⟨v,bad.2,small⟩⟩
    · rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
      norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestShortRelease

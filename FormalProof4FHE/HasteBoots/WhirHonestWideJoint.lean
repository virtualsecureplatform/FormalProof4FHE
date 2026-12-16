module
public import FormalProof4FHE.HasteBoots.WhirHonestWideEvidence
public import FormalProof4FHE.HasteBoots.WhirHonestWideGate

@[expose] public section
/-! Bound accepted runs lacking either output correctness or a complete joint report. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWideJoint
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestQueryState (collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirLifetimeSearch (path)
open WhirSharedMachine (history)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestQueryRule (verifier)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestWideRelease (late collection)
open WhirHonestWideOutput (dimensions tail)
open WhirHonestPrimaryRun (transfer collected FitsAt)
open WhirHonestWireIndex (changeFixed room)
open WhirHonestWidePrice (ceiling)
open WhirHonestScalarRelease (Report)

def Reported (w : World) :=
  ∃ (hl : 0 < u.base.gl) (hr : 0 < u.base.gr),
    Report (changeFixed ceiling u) recipes (room ceiling u recipes space) aux l fields hl hr w

def Complete (w : World) :=
  u.claim.output = WhirPbsRelation.result u.claim ∧ Reported u recipes space aux l fields w

private theorem checked (w : World) (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    WhirHonestQueryState.preflight u.base = true := by
  unfold verifier at ok
  split at ok
  · assumption
  · exact (ok rfl).elim

theorem evidence :
    ∃ e : Set World, law e + 1 / 2^105 ≤ 1 / 2^77 ∧ ∀ w ∉ e,
      value (verifier u recipes space aux l fields) w ≠ none →
      FitsAt u recipes space aux l fields ceiling w →
      Complete u recipes space aux l fields w := by
  by_cases yes : ∃ w, value (verifier u recipes space aux l fields) w ≠ none ∧
      FitsAt u recipes space aux l fields ceiling w
  · obtain ⟨w,ok,short⟩ := yes
    obtain ⟨hl,hr⟩ := WhirHonestOuterRisk.groups u recipes space aux l fields w ok
    obtain ⟨hn,small⟩ := dimensions u recipes space aux l fields w ok
    have le := (Nat.le_add_left _ _).trans small
    obtain ⟨ab,right⟩ := Bool.and_eq_true_iff.mp (checked u recipes space aux l fields w ok)
    have left := (Bool.and_eq_true_iff.mp ab).2
    let v := changeFixed ceiling u
    let r := room ceiling u recipes space
    obtain ⟨gl,gr⟩ := WhirHonestWideEvidence.groups v recipes r aux l fields hl hr rfl w
      (transfer u recipes space aux l fields hl hr _ le w short ok).2.2
    obtain ⟨e,price,good⟩ := WhirHonestWideEvidence.certified v recipes r aux l fields hl hr
      u.base.budget ⟨left,right⟩ rfl gl gr hn
    refine ⟨e,price,?_⟩
    intro x out hit fit
    obtain ⟨len,window,matched⟩ := transfer u recipes space aux l fields hl hr _ le x fit hit
    obtain ⟨eq,report⟩ := good x out len window matched
    exact ⟨eq,hl,hr,report⟩
  · refine ⟨∅,?_,fun w _ ok fit => (yes ⟨w,ok,fit⟩).elim⟩
    rw [measure_empty,zero_add]
    exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by decide : 77 ≤ 105)) _

theorem joint :
    law {w | value (verifier u recipes space aux l fields) w ≠ none ∧
      ¬ Complete u recipes space aux l fields w} ≤ 1 / 2^77 := by
  by_cases yes : ∃ w, value (verifier u recipes space aux l fields) w ≠ none
  · obtain ⟨w,ok⟩ := yes
    have small := (dimensions u recipes space aux l fields w ok).2
    obtain ⟨e,price,good⟩ := evidence u recipes space aux l fields
    have slow := (WhirHonestWideRelease.long u recipes space aux l fields 8 (by decide)).trans
      (tail u l small)
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans
      ((add_le_add le_rfl slow).trans price))
    rintro v ⟨hit,bad⟩
    by_cases long : v ∈ late u recipes space aux l fields 8
    · exact .inr long
    left
    have short : cost (collectState u recipes space aux l fields) v ≤ collection u l 8 :=
      le_of_not_gt long
    by_contra out
    exact bad (good v out hit (collected u recipes space aux l fields ceiling v
      ((Nat.add_le_add_right short _).trans small) hit))
  · refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    exact fun w bad => False.elim (yes ⟨w,bad.1⟩)

theorem reports :
    law {w | value (verifier u recipes space aux l fields) w ≠ none ∧
      ¬ Reported u recipes space aux l fields w} ≤ 1 / 2^77 := by
  refine (measure_mono ?_).trans (joint u recipes space aux l fields)
  exact fun _ bad => ⟨bad.1,fun ok => bad.2 ok.2⟩

open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans)
open WhirHonestWideGate (outer original rejected)

variable (s : Checked) (header : Roots → Fields s.design.c.index s.design.c.k)

def issued (w : World) := ∃ h : s.ready = true, let i := inputs s h
  Reported (fixed i) (plans i) (WhirHonestQueryInputs.space i) aux l header w

theorem checkedJoint :
    law {w | value (outer s aux l header) w ≠ none ∧
      (WhirHonestGateVerifier.falseClaim s ∨ ¬ issued aux l s header w)} ≤ 1 / 2^77 := by
  by_cases h : s.ready = true
  · rw [original s aux l header h]
    let i := inputs s h
    refine (measure_mono ?_).trans (joint (fixed i) (plans i) (WhirHonestQueryInputs.space i)
      aux l header)
    rintro w ⟨hit,bad⟩
    refine ⟨hit,fun ok => ?_⟩
    exact bad.elim (fun ne => ne ok.1) (fun no => no ⟨h,ok.2⟩)
  · rw [rejected s aux l header h]
    refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    exact fun w bad => (bad.1 rfl).elim

end
end FormalProof4FHE.HasteBoots.WhirHonestWideJoint

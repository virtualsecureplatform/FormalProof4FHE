module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamEvidence

public import FormalProof4FHE.HasteBoots.WhirHonestStreamPass

@[expose] public section
/-! Joint report and PBS output for the separately installed package. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamInstalledJoint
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

open WhirHonestInstalledState (pre)
open WhirHonestStreamPass (Pass transfer dimensions)
open WhirHonestStreamEvidence (Report)
open WhirHonestWideInstalled (allowance)
open WhirHonestAdaptivePlan (cost)
open WhirHonestWireIndex (changeFixed room)
open WhirHonestWidePrice (ceiling)

def Reported (w : World) :=
  ∃ (hl : 0 < u.base.gl) (hr : 0 < u.base.gr),
    Report (changeFixed ceiling u) recipes (room ceiling u recipes space) aux l fields hl hr w

def Complete (w : World) :=
  u.claim.output = WhirPbsRelation.result u.claim ∧ Reported u recipes space aux l fields w

def late : Set World := {w | allowance u l 8 < cost (pre u recipes space aux l fields) w}

private theorem short (w : World) (ok : Pass u recipes space aux l fields w)
    (outside : w ∉ late u recipes space aux l fields) :
    cost (pre u recipes space aux l fields) w + u.base.budget ≤ ceiling :=
  (Nat.add_le_add_right (le_of_not_gt outside) _).trans
    (dimensions u recipes space aux l fields w ok).2.2

theorem evidence :
    ∃ e : Set World, law e + 1 / 2^105 ≤ 1 / 2^78 ∧ ∀ w ∉ e,
      Pass u recipes space aux l fields w →
      w ∉ late u recipes space aux l fields →
      Complete u recipes space aux l fields w := by
  by_cases yes : ∃ w, Pass u recipes space aux l fields w ∧ w ∉ late u recipes space aux l fields
  · obtain ⟨w,ok,fast⟩ := yes
    obtain ⟨hl,hr⟩ := WhirHonestStreamPass.groups u recipes space aux l fields w ok
    obtain ⟨guard,hn,_⟩ := dimensions u recipes space aux l fields w ok
    obtain ⟨ab,right⟩ := Bool.and_eq_true_iff.mp guard
    have left := (Bool.and_eq_true_iff.mp ab).2
    let v := changeFixed ceiling u
    let r := room ceiling u recipes space
    obtain ⟨gl,gr⟩ := WhirHonestStreamEvidence.groups v recipes r aux l fields hl hr rfl w
      (transfer u recipes space aux l fields hl hr _ w (short u recipes space aux l fields w ok fast) ok).2.2
    obtain ⟨e,price,good⟩ := WhirHonestStreamEvidence.certified v recipes r aux l fields hl hr
      u.base.budget ⟨left,right⟩ rfl gl gr hn
    refine ⟨e,price,?_⟩
    intro x out hit fit
    obtain ⟨len,window,matched⟩ := transfer u recipes space aux l fields hl hr _ x
      (short u recipes space aux l fields x hit fit) hit
    obtain ⟨eq,report⟩ := good x out len window matched
    exact ⟨eq,hl,hr,report⟩
  · refine ⟨∅,?_,fun w _ ok fit => (yes ⟨w,ok,fit⟩).elim⟩
    rw [measure_empty,zero_add]
    exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by decide : 78 ≤ 105)) _

theorem joint :
    law {w | Pass u recipes space aux l fields w ∧ ¬ Complete u recipes space aux l fields w} ≤
      1 / 2^78 := by
  by_cases yes : ∃ w, Pass u recipes space aux l fields w
  · obtain ⟨w,ok⟩ := yes
    have small := (dimensions u recipes space aux l fields w ok).2.2
    obtain ⟨e,price,good⟩ := evidence u recipes space aux l fields
    have slow : law (late u recipes space aux l fields) ≤ 1 / 2^105 := by
      refine (WhirHonestWideInstalled.overrun u recipes space aux l fields 8 (by decide)).trans ?_
      have le := (Nat.le_add_right _ _).trans (small.trans (by decide : ceiling ≤ 2^49))
      have h : (allowance u l 8 : ENNReal) ≤ 2^49 := by exact_mod_cast le
      refine (mul_le_mul' h WhirHonestShortReserve.eight).trans ?_
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
      norm_num
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans
      ((add_le_add le_rfl slow).trans price))
    rintro v ⟨hit,bad⟩
    by_cases long : v ∈ late u recipes space aux l fields
    · exact .inr long
    left
    by_contra out
    exact bad (good v out hit long)
  · refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    exact fun w bad => False.elim (yes ⟨w,bad.1⟩)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamInstalledJoint

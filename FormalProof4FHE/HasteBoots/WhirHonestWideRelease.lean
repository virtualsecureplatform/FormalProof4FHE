module
public import FormalProof4FHE.HasteBoots.WhirHonestWidePrice

@[expose] public section
/-! Unconditional size-dependent error for the original verifier, including long collection runs. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWideRelease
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

open WhirHonestSelectedVerifier (incorrect)
open WhirHonestRuleRisk (violation)

open WhirHonestPrimaryRun (transfer collected)
open WhirHonestWideOpening (price)
open WhirHonestShortHistory (count)
open WhirHonestAdaptiveWire (select)

def collection (cut : ℕ) := count l u (min u.base.fuel cut)

def overflow (cut : ℕ) :=
  if u.base.fuel ≤ cut then (0 : ENNReal)
  else (count l u cut : ENNReal) * WhirHonestScalarLoss.loss cut

def late (cut : ℕ) : Set World :=
  {w | collection u l cut < cost (collectState u recipes space aux l fields) w}

theorem long (cut : ℕ) (pos : 0 < cut) :
    law (late u recipes space aux l fields cut) ≤ overflow u l cut := by
  unfold overflow late collection
  split
  · rename_i small
    rw [min_eq_left small]
    refine (measure_mono (t := ∅) ?_).trans measure_empty.le
    exact fun w bad => False.elim ((not_lt.mpr
      (WhirHonestOuterCost.collector l w u recipes space aux fields)) bad)
  · rename_i large
    rw [min_eq_right (le_of_not_ge large)]
    exact WhirHonestShortHistory.overrun l u recipes space aux fields cut pos

private theorem large (pow18 : Bool) (q b n : ℕ) (h : 2^128 < q) :
    1 ≤ price pow18 q b n := by
  have one : 1 ≤ ((q+1 : ℕ) : ENNReal) * (1 / 2^128) := by
    rw [← mul_div_assoc,mul_one,ENNReal.le_div_iff_mul_le
      (by left; positivity) (by left; finiteness),one_mul]
    exact_mod_cast (le_trans h.le (Nat.le_succ q))
  unfold price WhirHonestWindowBridge.budget WhirHonestWindowBridge.ledger WhirBatchBridge.budget
  exact one.trans (le_add_self.trans (le_self_add.trans (le_self_add.trans
    (le_self_add.trans (le_self_add.trans le_self_add)))))

private theorem correct (hl : 0 < u.base.gl) (hr : 0 < u.base.gr)
    (b : ℕ) (hq : u.base.budget ≤ 2^128) :
    ∃ e : Set World, law e ≤ price u.base.pow18 u.base.budget b u.base.n ∧ ∀ w ∉ e,
      WhirHonestWindowMatched.Fits u recipes space aux l fields hl hr b w →
      Matched u recipes space aux l fields hl hr w → ¬ incorrect u := by
  let _ := u.base.nz
  let pre := collectState u recipes space aux l fields
  let choose := select u recipes space fields hl hr
  obtain ⟨e,se,he⟩ := WhirHonestWideOpening.machineWindow u.base.pow18 u.base.d u.base.ctx
    u.base.budget pre choose b (WhirHonestNonceState.guarded u recipes space aux l fields) hq
  refine ⟨e,se,?_⟩
  rintro w out fit ⟨⟨a,p,o⟩,_,hit⟩ bad
  obtain ⟨⟨_,ext,_,_,zero,gates⟩,_⟩ := he w out fit a p o hit
  exact bad (WhirPbsRelation.correct (a := ext.base 0) (g := ext.base 3) ⟨zero,gates⟩
    (WhirHonestAdaptiveOutput.installed u recipes space fields hl hr
      (WhirGroundQueries.answer pre w) a))


theorem bounded (q cut : ℕ) (pos : 0 < cut) (fit : collection u l cut + u.base.budget ≤ q) :
    law (violation u recipes space aux l fields) ≤
      price u.base.pow18 q u.base.budget u.base.n + overflow u l cut := by
  rcases le_or_gt q (2^128) with hq|big
  · by_cases yes : ∃ w, value (verifier u recipes space aux l fields) w ≠ none
    · obtain ⟨w,ok⟩ := yes
      obtain ⟨hl,hr⟩ := WhirHonestOuterRisk.groups u recipes space aux l fields w ok
      obtain ⟨e,se,he⟩ := correct (changeFixed q u)
        recipes (room q u recipes space) aux l fields hl hr u.base.budget hq
      refine (measure_mono ?_).trans ((measure_union_le _ _).trans
        (add_le_add se (long u recipes space aux l fields cut pos)))
      rintro v ⟨bad,okv⟩
      by_cases slow : v ∈ late u recipes space aux l fields cut
      · exact .inr slow
      left
      have short : cost (collectState u recipes space aux l fields) v ≤ collection u l cut :=
        le_of_not_gt slow
      have small := collected u recipes space aux l fields q v
        ((Nat.add_le_add_right short _).trans fit) okv
      obtain ⟨_,window,matched⟩ := transfer u recipes space aux l fields hl hr q
        ((Nat.le_add_left _ _).trans fit) v small okv
      by_contra out
      exact he v out window matched bad
    · refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
      exact fun v bad => False.elim (yes ⟨v,bad.2⟩)
  · exact (prob_le_one).trans ((large _ _ _ _ big).trans le_self_add)

def risk (cut : ℕ) :=
  price u.base.pow18 (collection u l cut + u.base.budget) u.base.budget u.base.n + overflow u l cut

theorem output :
    law (violation u recipes space aux l fields) ≤ ⨅ k : ℕ, risk u l (k+1) :=
  le_iInf fun k => bounded u recipes space aux l fields _ (k+1) (Nat.succ_pos _) le_rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestWideRelease

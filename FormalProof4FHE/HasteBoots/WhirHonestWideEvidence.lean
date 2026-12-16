module
public import FormalProof4FHE.HasteBoots.WhirHonestWideStages

@[expose] public section
/-! Combine transcript evidence and output correctness without paying for extraction twice. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWideEvidence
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
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (program)
open WhirHonestAdaptiveWire (select)
open WhirRepresentative (step)
open WhirSharedMachine (history)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

open WhirHonestWindowMatched (Fits)
open WhirHonestWidePrice (ceiling)
open WhirHonestWindowStages (Routes)
open WhirHonestWireRun (Matched)
open WhirHonestAdaptivePlan (cost)
open WhirHonestScalarRelease (Report)
open WhirProbeRound (total)

private theorem price (q : ℕ) (hq : q = ceiling) :
    (3 / 2^81 + 1 / 2^82) + (WhirHonestMainProtection.cost q + (total q + total q)) +
      WhirPriorScalars.rate q 1 + 1 / 2^105 ≤ 1 / 2^78 := by
  rw [add_assoc (3 / 2^81 + 1 / 2^82),hq]
  have small := (add_le_add le_self_add le_rfl).trans WhirHonestWideReserve.checks
  refine (add_le_add (add_le_add le_rfl small) le_rfl).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat]
  norm_num

theorem groups (hq : u.base.budget = ceiling) (w : World)
    (matched : Matched u recipes space aux l fields posL posR w) :
    u.base.gl ≤ 2^64 ∧ u.base.gr ≤ 2^64 := by
  let _ := u.base.nz
  obtain ⟨⟨a,p,o⟩,_,hit⟩ := matched
  have h := (WhirHonestAdaptiveReceipts.state u recipes space aux l fields posL posR w a p o hit).2
  unfold ceiling at hq
  constructor <;> omega

theorem certified (cap : ℕ) (routes : Routes u) (hq : u.base.budget = ceiling)
    (hl : u.base.gl ≤ 2^64) (hr : u.base.gr ≤ 2^64) (hn : cap * u.base.n ≤ 2^140) :
    ∃ e : Set World, law e + 1 / 2^105 ≤ 1 / 2^78 ∧ ∀ w ∉ e,
      cost (collectState u recipes space aux l fields) w ≤ u.base.budget →
      Fits u recipes space aux l fields posL posR cap w →
      Matched u recipes space aux l fields posL posR w →
      u.claim.output = WhirPbsRelation.result u.claim ∧
        Report u recipes space aux l fields posL posR w := by
  let _ := u.base.nz
  let pre := collectState u recipes space aux l fields
  let sel := select u recipes space fields posL posR
  let start := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel
  have room : WhirHonestFourRoots.budget l ≤ u.base.budget := by
    rw [hq]
    exact (WhirHonestWideDimensions.roots l).trans (by decide)
  obtain ⟨e,se,he⟩ := WhirHonestWideStages.protectedRun u recipes space aux l fields posL posR
    cap routes hq hl hr hn
  obtain ⟨f,sf,hf⟩ := WhirHonestMainProtection.selected u recipes space aux l fields start
  obtain ⟨g,sg,hg⟩ := WhirHonestMeasuredRelease.tests u recipes space aux l fields posL posR
  obtain ⟨b,sb,hb⟩ := WhirHonestFallbackRun.charge u recipes space aux l fields posL posR room
  have fg := (measure_union_le f g).trans (add_le_add sf sg)
  have all := (measure_union_le e (f ∪ g)).trans (add_le_add se fg)
  refine ⟨(e ∪ (f ∪ g)) ∪ b,(add_le_add ((measure_union_le _ _).trans
    (add_le_add all sb)) le_rfl).trans (price _ hq),?_⟩
  intro w out len fit hit
  simp only [Set.mem_union,not_or] at out
  obtain ⟨root,ok⟩ := hb w out.2 hit
  obtain ⟨safe,wire⟩ := he w out.1.1 fit root
  refine ⟨?_,WhirHonestScalarRelease.aligned u recipes space aux l fields posL posR w root hit
    ⟨⟨safe,hf w out.1.2.1⟩,wire,ok⟩ (hg w out.1.2.2 len)⟩
  obtain ⟨v,_,done⟩ := hit
  exact WhirHonestAdaptiveOutput.output u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel
    u.claim (WhirHonestAdaptiveOutput.installed u recipes space fields posL posR) w safe.1 v done

end
end FormalProof4FHE.HasteBoots.WhirHonestWideEvidence

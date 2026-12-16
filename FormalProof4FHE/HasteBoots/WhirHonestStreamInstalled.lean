module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamClaims
public import FormalProof4FHE.HasteBoots.WhirHonestWideSelection
import all FormalProof4FHE.HasteBoots.WhirHonestStreamHistory
import all FormalProof4FHE.HasteBoots.WhirHonestWindowOutput
import all FormalProof4FHE.HasteBoots.WhirHonestOuterRisk
import all FormalProof4FHE.HasteBoots.WhirHonestOuterTransfer
import all FormalProof4FHE.HasteBoots.WhirHonestInstalledRisk
import all FormalProof4FHE.HasteBoots.WhirHonestWideOutput

@[expose] public section
/-! Certify every registered claim for the installed package using its own root pass. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamInstalled
open MeasureTheory InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots budget)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestQueryState (decode State)
open WhirHonestAdaptiveWire (select)
open WhirHonestAdaptivePlan (value cost)
open WhirGroundQueries (answer)
open WhirHonestInstalledRisk (unpack)
open WhirHonestInstalledState (pre exactState guarded)
open WhirHonestInstalledRoots (extra)
open WhirHonestStreamHistory (count)
open WhirHonestStreamCache (packed)
open WhirHonestStreamPrice (cap)
open WhirHonestStreamReplay (selected claims)
open WhirHonestAdaptiveClaims (completed sound)
open WhirHonestQueryRisk (violation)
open WhirHonestWideOpening (price)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

def allowance := count l u + extra l

private theorem collector (w : World) :
    WhirHonestStreamScalar.Bound w (pre u recipes space aux l fields) (allowance u l) := by
  unfold allowance count pre
  rw [Nat.add_assoc, Nat.add_comm (budget l) (extra l)]
  apply WhirHonestStreamHistory.lastPair w _ _
    (WhirHonestStreamHistory.record l w u recipes space aux fields)
  intro t
  unfold WhirHonestInstalledPacket.commit WhirHonestInstalledPacket.roots
  exact (WhirHonestInstalledRoots.exactRun _ _ _ _ _ _ w).2

theorem packedCost (w : World) :
    cost (packed (pre u recipes space aux l fields)) w ≤ allowance u l :=
  WhirHonestStreamHistory.compact w _ (guarded u recipes space aux l fields) _
    (collector u recipes space aux l fields w)

def certified (w : World) :=
  let _ := u.base.nz
  ∃ (hl : 0 < u.base.gl) (hr : 0 < u.base.gr),
    let s := select u recipes space fields hl hr (answer (pre u recipes space aux l fields) w)
    ∃ a, completed u.base.pow18 u.base.d u.base.ctx u.base.budget s w a ∧ sound s a

def bad : Set World := {w |
  value (WhirStatement.verifier (compiled (WhirHonestQuerySelector.installed aux l u w
    (WhirHonestQuerySampling.selected u recipes space aux l fields w)))) w ≠ none ∧
  ¬ certified u recipes space aux l fields w}

private theorem decoded (w : World) (h : w ∈ bad u recipes space aux l fields) :
    value (WhirStatement.verifier (compiled (decode u recipes space fields
      (answer (pre u recipes space aux l fields) w)))) w ≠ none := by
  rw [exactState]
  exact h.1

theorem dimensions (w : World) (h : w ∈ bad u recipes space aux l fields) :
    u.base.budget * u.base.n ≤ 2^140 ∧ allowance u l + u.base.budget ≤ cap := by
  have ok := decoded u recipes space aux l fields w h
  have pass := WhirHonestWindowOutput.check _ w ok
  unfold decode at pass
  rw [WhirHonestQueryState.static_guard] at pass
  obtain ⟨limit,hn,_⟩ := (WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
    u.base.budget u.base.n).mp pass
  have sizes := WhirHonestWideOutput.selected u _ _ w (WhirHonestInstalledRisk.passed u _ _ w ok)
  refine ⟨hn,?_⟩
  unfold allowance cap
  rw [WhirHonestStreamHistory.formula]
  have := WhirHonestWideInstalled.extra_le l
  have roots := WhirHonestWideDimensions.roots l
  have requests := WhirHonestWideLookup.requests_le u
  omega

set_option maxHeartbeats 1600000 in
theorem joint (q : ℕ) (hq : q ≤ 2^128) (room : allowance u l + u.base.budget ≤ q) :
    law (bad u recipes space aux l fields) ≤ price u.base.pow18 q u.base.budget u.base.n := by
  rcases Set.eq_empty_or_nonempty (bad u recipes space aux l fields) with empty|⟨w,h⟩
  · rw [empty,measure_empty]
    exact bot_le
  have pass := WhirHonestInstalledRisk.passed u _ _ w (decoded u recipes space aux l fields w h)
  obtain ⟨hl,hr⟩ := WhirHonestOuterRisk.positive u _ _ w pass
  let _ := u.base.nz
  let sel := select u recipes space fields hl hr
  have bound := claims u.base.pow18 u.base.d u.base.ctx q u.base.budget
    (pre u recipes space aux l fields) sel (guarded u recipes space aux l fields) hq
    (fun v => (Nat.add_le_add_right (packedCost u recipes space aux l fields v) _).trans room)
  refine (measure_mono ?_).trans bound
  intro v loss
  have ok := WhirHonestInstalledRisk.passed u _ _ v (decoded u recipes space aux l fields v loss)
  obtain ⟨⟨a,p,o⟩,hit⟩ := WhirHonestOuterTransfer.state u recipes space fields hl hr
    (answer (pre u recipes space aux l fields) v) v ok
  change WhirHonestViewRisk.failure _ _ _ _ _ v
  unfold WhirHonestViewRisk.failure
  rw [selected]
  exact ⟨a,⟨p,o,hit⟩,fun good => loss.2 ⟨hl,hr,a,⟨p,o,hit⟩,good⟩⟩

theorem registered :
    law (bad u recipes space aux l fields) ≤ 5 / 2^83 := by
  by_cases yes : ∃ w, w ∈ bad u recipes space aux l fields
  · obtain ⟨w,ok⟩ := yes
    obtain ⟨hn,room⟩ := dimensions u recipes space aux l fields w ok
    exact (joint u recipes space aux l fields cap WhirHonestStreamPrice.range room).trans
      (WhirHonestStreamPrice.full _ _ _ hn)
  · refine (measure_mono (t := (∅ : Set World)) ?_).trans (measure_empty.le.trans bot_le)
    exact fun w h => (yes ⟨w,h⟩).elim

theorem smaller (hn : u.base.budget * u.base.n ≤ 2^135) :
    law (bad u recipes space aux l fields) ≤ 1 / 2^81 := by
  by_cases yes : ∃ w, w ∈ bad u recipes space aux l fields
  · obtain ⟨w,ok⟩ := yes
    have room := (dimensions u recipes space aux l fields w ok).2
    exact (joint u recipes space aux l fields cap WhirHonestStreamPrice.range room).trans
      (WhirHonestStreamPrice.small _ _ _ hn)
  · refine (measure_mono (t := (∅ : Set World)) ?_).trans (measure_empty.le.trans bot_le)
    exact fun w h => (yes ⟨w,h⟩).elim

theorem tighter (small : u.base.rl + u.base.rr ≤ 6597069455593) :
    law (bad u recipes space aux l fields) ≤ 1 / 2^81 := by
  rcases Set.eq_empty_or_nonempty (bad u recipes space aux l fields) with empty|⟨w,h⟩
  · rw [empty,measure_empty]
    exact bot_le
  have ok := decoded u recipes space aux l fields w h
  have pass := WhirHonestWindowOutput.check _ w ok
  unfold decode at pass
  rw [WhirHonestQueryState.static_guard] at pass
  obtain ⟨limit,hn,_⟩ := (WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
    u.base.budget u.base.n).mp pass
  refine (joint u recipes space aux l fields WhirHonestWidePrice.limit
    WhirHonestWidePrice.range.2 ?_).trans
      ((le_add_right le_rfl).trans (WhirHonestWidePrice.output _ _ _ hn))
  unfold allowance WhirHonestWidePrice.limit
  rw [WhirHonestStreamHistory.formula]
  have := WhirHonestWideInstalled.extra_le l
  have roots := WhirHonestWideDimensions.roots l
  have requests := WhirHonestWideLookup.requests_le u
  omega

private theorem accepts (f : Fixed) (w : World)
    (h : w ∈ WhirPbsCase.wrong (WhirPbsAssignment.request (WhirFixedAssignment.assignment f))) :
    value (WhirStatement.verifier (compiled f)) w ≠ none := h.2

private theorem splitLoss (st : State) (w : World) (f : Fixed)
    (eq : decode u recipes space fields st = f)
    (loss : w ∈ WhirPbsCase.wrong (WhirPbsAssignment.request (WhirFixedAssignment.assignment f))) :
    value (WhirStatement.verifier (compiled f)) w ≠ none ∧ u.claim.output ≠ WhirPbsRelation.result u.claim :=
  ⟨accepts f w loss,(unpack u recipes space fields st w f eq loss).1⟩

private theorem fromClaim (w : World) (no : u.claim.output ≠ WhirPbsRelation.result u.claim) :
    ¬ certified u recipes space aux l fields w := by
  rintro ⟨hl,hr,a,_,good⟩
  exact no (good u.claim (WhirHonestAdaptiveOutput.installed u recipes space fields hl hr _ a))

private theorem link (w : World) (f : Fixed)
    (eq : decode u recipes space fields (answer (pre u recipes space aux l fields) w) = f)
    (loss : w ∈ WhirPbsCase.wrong (WhirPbsAssignment.request (WhirFixedAssignment.assignment f))) :
    value (WhirStatement.verifier (compiled f)) w ≠ none ∧ ¬ certified u recipes space aux l fields w := by
  obtain ⟨ok,ne⟩ := splitLoss u recipes space fields _ w f eq loss
  exact ⟨ok,fromClaim u recipes space aux l fields w ne⟩

private theorem subset (f : World → Fixed)
    (eq : ∀ w, decode u recipes space fields (answer (pre u recipes space aux l fields) w) = f w) :
    WhirHonestWindowOutput.Loss f ⊆ {w |
      value (WhirStatement.verifier (compiled (f w))) w ≠ none ∧
      ¬ certified u recipes space aux l fields w} := by
  intro w loss
  exact link u recipes space aux l fields w (f w) (eq w) loss

theorem included : violation aux l u recipes space fields ⊆ bad u recipes space aux l fields :=
  subset u recipes space aux l fields (fun w => WhirHonestQuerySelector.installed aux l u w
    (WhirHonestQuerySampling.selected u recipes space aux l fields w))
    (exactState u recipes space aux l fields)

theorem output : law (violation aux l u recipes space fields) ≤ 5 / 2^83 :=
  (measure_mono (included u recipes space aux l fields)).trans
    (registered u recipes space aux l fields)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamInstalled

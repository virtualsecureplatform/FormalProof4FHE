module
public import FormalProof4FHE.HasteBoots.WhirHonestWideGate
import all FormalProof4FHE.HasteBoots.WhirHonestShortHistory
import all FormalProof4FHE.HasteBoots.WhirHonestWindowOutput
import all FormalProof4FHE.HasteBoots.WhirHonestOuterRisk
import all FormalProof4FHE.HasteBoots.WhirHonestOuterTransfer
import all FormalProof4FHE.HasteBoots.WhirHonestInstalledRisk
import all FormalProof4FHE.HasteBoots.WhirHonestWideOutput

@[expose] public section
/-! Account for rereading the parent root in the installed verifier. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWideInstalled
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
open WhirHonestShortHistory (count)
open WhirHonestWidePrice (ceiling limit)
open WhirHonestQueryRisk (violation)
open WhirHonestWindowOutput (Loss)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

def allowance (cut : ℕ) := count l u cut + extra l

theorem extra_le : extra l ≤ 2^16 := by
  unfold extra
  split
  · exact Nat.zero_le _
  · unfold WhirHonestRootSelector.Row.cost
    split <;> decide

theorem overrun (cut : ℕ) (pos : 0 < cut) :
    law {w | allowance u l cut < cost (pre u recipes space aux l fields) w} ≤
      (allowance u l cut : ENNReal) * WhirHonestScalarLoss.loss cut := by
  apply WhirHonestShortScalar.tail u.base.d cut
  intro w
  unfold allowance count pre
  rw [Nat.add_assoc, Nat.add_comm (budget l) (extra l)]
  apply WhirHonestShortHistory.lastPair w cut _ _ _
    (WhirHonestShortHistory.record l w u recipes space aux fields cut pos)
  intro t
  unfold WhirHonestInstalledPacket.commit WhirHonestInstalledPacket.roots
  exact (WhirHonestInstalledRoots.exactRun _ _ _ _ _ _ w).2

private theorem sizes (p : OracleProgram.Program State) (f : World → Fixed)
    (same : ∀ w, decode u recipes space fields (answer p w) = f w) (w : World) (bad : w ∈ Loss f) :
    u.base.budget ≤ 2^46 ∧ u.base.budget * u.base.n ≤ 2^140 ∧
      allowance u l 8 + u.base.budget ≤ ceiling := by
  have eq := same w
  have pass := WhirHonestWindowOutput.check (compiled (f w)) w bad.2
  rw [← eq] at pass
  unfold decode at pass
  rw [WhirHonestQueryState.static_guard] at pass
  obtain ⟨cap,hn,_⟩ := (WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
    u.base.budget u.base.n).mp pass
  have ok := (unpack u recipes space fields (answer p w) w (f w) eq bad).2
  have sizes := WhirHonestWideOutput.selected u _ _ w ok
  refine ⟨cap,hn,?_⟩
  unfold allowance ceiling
  rw [WhirHonestShortRelease.formula]
  have := extra_le l
  have roots := WhirHonestWideDimensions.roots l
  have requests := WhirHonestWideLookup.requests_le u
  omega

section
open WhirLookupRegistration (Setup)
open WhirHonestAdaptiveVerifier (Selection program)
open WhirHonestAdaptiveOutput (RegisteredAt)
open WhirRepresentative (step)
open WhirSharedMachine (history)
open WhirPbsRelation (Claim result)
open WhirHonestOuterRun (core lift reindex)
open WhirHonestWideOpening (price)

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {X : Type}
    (pow18 : Bool) (pr ctx : Digest) (q b : ℕ) (pre : OracleProgram.Program X)
    (choose : X → Selection br ks index n m k)

private theorem sound (guarded : WhirHonestNonceScope.Guarded pre) (hq : q ≤ 2^128)
    (x : Claim) (reg : ∀ st, RegisteredAt (choose st) x) :
    ∃ e : Set World, law e ≤ price pow18 q b n ∧ ∀ w ∉ e, cost pre w + b ≤ q → ∀ v,
      (history (step k) b (core pow18 pr ctx b (choose (answer pre w))) w).1 = .inr (some v) →
      x.output = result x := by
  obtain ⟨e,se,he⟩ := WhirHonestWideOpening.machineWindow pow18 pr ctx q pre choose b guarded hq
  refine ⟨e,se,?_⟩
  rintro w out room ⟨a,p,o⟩ hit
  have full := lift pow18 pr ctx b pre choose w _ q room hit
  rw [reindex pow18 pr ctx b q] at hit
  have fit := WhirHonestWindowTrials.suffix pre q b
    (fun x => core pow18 pr ctx q (choose x)) w
    (((WhirPrefixCongruence.done b _).mp hit).1)
  obtain ⟨⟨_,ext,_,_,zero,gates⟩,_⟩ := he w out (.inr fit) a p o full
  exact WhirPbsRelation.correct (a := ext.base 0) (g := ext.base 3)
    ⟨zero,gates⟩ (reg (answer pre w) a)

end

private theorem generic (p : OracleProgram.Program State) (f : World → Fixed)
    (same : ∀ w, decode u recipes space fields (answer p w) = f w)
    (guard : WhirHonestNonceScope.Guarded p) (q cut : ℕ) (hq : q ≤ 2^128)
    (slowBound : law {w | allowance u l cut < cost p w} ≤
      (allowance u l cut : ENNReal) * WhirHonestScalarLoss.loss cut)
    (room : allowance u l cut + u.base.budget ≤ q) :
    law (Loss f) ≤
      WhirHonestWideOpening.price u.base.pow18 q u.base.budget u.base.n +
        (allowance u l cut : ENNReal) * WhirHonestScalarLoss.loss cut := by
  rcases Set.eq_empty_or_nonempty (Loss f) with empty|⟨w,bad⟩
  · rw [empty,measure_empty]
    exact bot_le
  have pass := (unpack u recipes space fields (answer p w) w (f w) (same w) bad).2
  obtain ⟨hl,hr⟩ := WhirHonestOuterRisk.positive u _ _ w pass
  let _ := u.base.nz
  let sel := select u recipes space fields hl hr
  obtain ⟨e,se,he⟩ := sound u.base.pow18 u.base.d u.base.ctx q
    u.base.budget p sel guard hq u.claim (WhirHonestAdaptiveOutput.installed u recipes space fields hl hr)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add se slowBound))
  intro v loss
  by_cases late : allowance u l cut < cost p v
  · exact .inr late
  left
  have le := (Nat.add_le_add_right (le_of_not_gt late) _).trans room
  obtain ⟨ne,ok⟩ := unpack u recipes space fields (answer p v) v (f v) (same v) loss
  obtain ⟨x,hit⟩ := WhirHonestOuterTransfer.state u recipes space fields hl hr (answer p v) v ok
  by_contra out
  exact ne (he v out le x hit)

private def installed (w : World) := WhirHonestQuerySelector.installed aux l u w
  (WhirHonestQuerySampling.selected u recipes space aux l fields w)

theorem dimensions (w : World) (bad : w ∈ violation aux l u recipes space fields) :
    u.base.budget ≤ 2^46 ∧ u.base.budget * u.base.n ≤ 2^140 ∧
      allowance u l 8 + u.base.budget ≤ ceiling :=
  sizes u recipes space l fields (pre u recipes space aux l fields)
    (installed u recipes space aux l fields) (exactState u recipes space aux l fields) w bad

theorem bounded (q cut : ℕ) (pos : 0 < cut) (hq : q ≤ 2^128)
    (room : allowance u l cut + u.base.budget ≤ q) :
    law (violation aux l u recipes space fields) ≤
      WhirHonestWideOpening.price u.base.pow18 q u.base.budget u.base.n +
        (allowance u l cut : ENNReal) * WhirHonestScalarLoss.loss cut :=
  generic u recipes space l fields (pre u recipes space aux l fields)
    (installed u recipes space aux l fields) (exactState u recipes space aux l fields)
    (guarded u recipes space aux l fields) q cut hq
    (overrun u recipes space aux l fields cut pos) room

theorem precise : law (violation aux l u recipes space fields) ≤ 3 / 2^81 := by
  rcases Set.eq_empty_or_nonempty (violation aux l u recipes space fields) with empty|⟨w,bad⟩
  · rw [empty,measure_empty]
    exact bot_le
  obtain ⟨_,hn,room⟩ := dimensions u recipes space aux l fields w bad
  refine (bounded u recipes space aux l fields ceiling 8 (by decide) (by decide) room).trans
    ((add_le_add le_rfl ?_).trans (WhirHonestWidePrice.precise _ _ _ hn))
  have le := (Nat.le_add_right _ _).trans (room.trans (by decide : ceiling ≤ 2^49))
  have h : (allowance u l 8 : ENNReal) ≤ 2^49 := by exact_mod_cast le
  refine (mul_le_mul' h WhirHonestShortReserve.eight).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

theorem output : law (violation aux l u recipes space fields) ≤ 1 / 2^79 := by
  refine (precise u recipes space aux l fields).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

theorem tighter (small : u.base.rl + u.base.rr ≤ 1199467160535) :
    law (violation aux l u recipes space fields) ≤ 1 / 2^81 := by
  rcases Set.eq_empty_or_nonempty (violation aux l u recipes space fields) with empty|⟨w,bad⟩
  · rw [empty,measure_empty]
    exact bot_le
  obtain ⟨cap,hn,_⟩ := dimensions u recipes space aux l fields w bad
  have room : allowance u l 8 + u.base.budget ≤ limit := by
    unfold allowance limit
    rw [WhirHonestShortRelease.formula]
    have := extra_le l
    have roots := WhirHonestWideDimensions.roots l
    have requests := WhirHonestWideLookup.requests_le u
    omega
  exact (bounded u recipes space aux l fields limit 8 (by decide) (by decide) room).trans
    ((add_le_add le_rfl (WhirHonestWidePrice.tail _ ((Nat.le_add_right _ _).trans room))).trans
      (WhirHonestWidePrice.output _ _ _ hn))

theorem threshold :
    let bad := WhirHonestQueryRisk.logs (WhirHonestWindowCalls.pick u recipes space aux l fields)
    WhirHonestLogCount.count bad * 2^79 ≤ 256 ^ WhirHonestLogCount.width bad := by
  apply (WhirHonestQueryRisk.exact_test _ 79).mp
  rw [WhirHonestWindowCalls.same]
  exact output u recipes space aux l fields

theorem auditOutput :
    law (WhirAcceptTransfer.event
      (WhirHonestSelectedVerifier.audit (WhirHonestWindowCalls.pick u recipes space aux l fields))
      WhirHonestSelectedVerifier.incorrect) ≤ 1 / 2^79 := by
  rw [← WhirHonestSelectedVerifier.wrong_eq,WhirHonestWindowCalls.same]
  exact output u recipes space aux l fields

end
end FormalProof4FHE.HasteBoots.WhirHonestWideInstalled

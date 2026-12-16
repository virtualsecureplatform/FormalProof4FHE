module
public import FormalProof4FHE.HasteBoots.WhirHonestShortRelease
import all FormalProof4FHE.HasteBoots.WhirHonestJointFold
import all FormalProof4FHE.HasteBoots.WhirHonestJointOod

@[expose] public section
/-! Charge cache stability once for all rounds, at an arbitrary joint command budget. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWideChecks
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirKeyCache (Selectors Stable)
open WhirMultiProof (Collision)
open WhirMerkleCache (cache)
open WhirNonceLocator (constant)
open WhirDynamicSchedule (loc1 loc2 loc3)
open WhirHonestFoldTests (tests)
open WhirOodBinding (Auxiliary)
open WhirHonestJointPlan (Setup joined program execution)
open WhirHonestJointOod (fixed same_run same_checks)
open WhirHonestJointFold (apply_tests common)
open WhirHonestAdaptiveRounds (start residual)
open WhirGroundQueries (answer)
open WhirRepresentative (step setup empty Geometry)
open WhirCausalTrace (selectors)
open WhirCausalOod (Checks)
open WhirNonceOffsets (initial)
open WhirInitialReplay (offset)
noncomputable section

def recovery (q : ℕ) := (9 * WhirCacheAgreement.risk q + WhirCacheAgreement.risk q) +
  (WhirSeedPrefix.risk q 32 + WhirSeedPrefix.risk q 32)

def folds (q : ℕ) := 4 * ((q : ENNReal) * (1 / 2^189))

section
variable {S R : Type} {g : ℕ} (pr ctx : Digest) (sel : Selectors)
    (machine : S → OracleMachine.Command S R) (s : S) (q l off : ℕ)

theorem bound (cfg : Auxiliary S R q g) :
    ∃ exc : Set World, law exc ≤ folds q ∧
      ∀ u ∉ exc, Stable machine s q pr ctx sel u → ¬ Collision (cache machine s q u) →
        tests pr ctx sel q l off cfg (history machine q s u).2 (cache machine s q u) u := by
  obtain ⟨e0,b0,h0⟩ := WhirCausalFold.block pr ctx sel machine s q
    cfg.first.toConfig 0 (constant l) off (fun v => v.base)
  obtain ⟨e1,b1,h1⟩ := WhirCausalFold.block pr ctx sel machine s q
    cfg.second.toConfig 1 (loc1 pr l) off (fun v _ => v.first)
  obtain ⟨e2,b2,h2⟩ := WhirCausalFold.block pr ctx sel machine s q
    cfg.third.toConfig 2 (loc2 pr l) off (fun v _ => v.second)
  obtain ⟨e3,b3,h3⟩ := WhirCausalFold.block pr ctx sel machine s q
    cfg.last 3 (loc3 pr l) off (fun v _ => v.third)
  refine ⟨WhirTotalView.bad ∪ ((e0 ∪ e1) ∪ (e2 ∪ e3)),?_,?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add WhirTotalView.null.le
      ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add b0 b1))
        ((measure_union_le _ _).trans (add_le_add b2 b3))))).trans ?_)
    unfold folds
    exact le_of_eq (by ring)
  intro u out stable clean
  simp only [Set.mem_union,not_or] at out
  obtain ⟨good,⟨n0,n1⟩,n2,n3⟩ := out
  exact ⟨clean,good,h0 u n0 stable good,h1 u n1 stable good,
    h2 u n2 stable good,h3 u n3 stable good⟩
end

variable {n m k g : ℕ} [NeZero k] {X : Type} (pre : OracleProgram.Program X)
    (choose : X → Setup n m k g) (pr ctx : Digest) (q : ℕ) (z : Geometry g)

def lost := WhirHonestLogRecovery.loss q (program pre (fixed choose z) pr ctx q) pr ctx
  (selectors pr (choose (answer pre (fun _ => 0))).pub)

theorem recover : law (lost pre choose pr ctx q z) ≤ recovery q := by
  let p := program pre (fixed choose z) pr ctx q
  let d := selectors pr (choose (answer pre (fun _ => 0))).pub
  obtain ⟨e,sz,ok⟩ := WhirKeyCache.simultaneous (step k) p q pr ctx d
  have col := (WhirFirstCache.collision (step k) p q).trans (WhirFirstCache.smaller q)
  refine (measure_union_le _ _).trans (add_le_add ?_ (WhirSeedPrefix.bound (step k) p q 32 le_rfl))
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add sz col))
  intro w bad
  by_cases h : w ∈ e
  · exact .inl h
  · right
    by_contra clean
    exact bad ⟨fun x hx => WhirKeyCache.same pr ctx d (ok w h x hx),clean⟩

theorem compatible (u : World) (out : u ∉ lost pre choose pr ctx q z) :
    u ∉ residual (joined pre (fixed choose z) pr ctx q (answer pre u)) := by
  exact fun bad => out ((WhirHonestLogRecovery.same q
    (congrArg Prod.snd (execution pre (fixed choose z) pr ctx q u)) pr ctx
    (selectors pr (choose (answer pre (fun _ => 0))).pub)).mp bad)

theorem points :
    ∃ exc : Set World, law exc ≤ WhirCausalOod.loss q ∧ ∀ u ∉ exc,
      WhirHonestJointOod.good (joined pre (fixed choose z) pr ctx q (answer pre u)) u := by
  let other := (choose (answer pre (fun _ => 0))).pub
  let s := program pre (fixed choose z) pr ctx q
  obtain ⟨e,se,ok⟩ := WhirCausalOod.continuation (step k) s q ctx (setup pr other q (empty z))
  refine ⟨e,se,?_⟩
  intro u out a p o tr hit
  let v := joined pre (fixed choose z) pr ctx q (answer pre u)
  have tail := (WhirCausalTrace.parts v.pr v.pub v.z v.q v.fuel v.init hit).2
  change WhirForkExecution.Passed u (WhirSharedMachine.history (step k) q (start v) u).2
    (WhirRepresentative.run pr v.pub q v.fuel (empty z) a p o) tr at tail
  have eq := congrArg Prod.snd (execution pre (fixed choose z) pr ctx q u)
  rw [same_run pr q z v.pub other,WhirPrefixCongruence.logs q eq] at tail
  change Checks q ctx (setup pr v.pub q (empty z)) (WhirMerkleCache.cache (step k) (start v) q u) p.proof tr
  rw [same_checks pr ctx q z v.pub other,WhirPrefixCongruence.cache_same q eq]
  exact ok u out _ _ _ _ _ _ _ _ _ tail

theorem fold :
    ∃ exc : Set World, law exc ≤ folds q ∧ ∀ u ∉ exc,
      u ∉ lost pre choose pr ctx q z → WhirHonestJointFold.good (joined pre (fixed choose z) pr ctx q (answer pre u)) u := by
  let a := (choose (answer pre (fun _ => 0))).pub
  let s := program pre (fixed choose z) pr ctx q
  obtain ⟨e,se,he⟩ := bound pr ctx (selectors pr a) (step k) s q
    (initial pr a) (offset pr a) (setup pr a q (empty z))
  refine ⟨e,se,?_⟩
  intro u out ready
  let v := joined pre (fixed choose z) pr ctx q (answer pre u)
  apply apply_tests pr q z v.pub v.fuel v.init u
  have eq := congrArg Prod.snd (execution pre (fixed choose z) pr ctx q u)
  change tests pr ctx (selectors pr v.pub) q (initial pr v.pub) (offset pr v.pub)
    (setup pr v.pub q (empty z)) (history (step k) q (start v) u).2
    (WhirMerkleCache.cache (step k) (start v) q u) u
  rw [common pr ctx q z v.pub a,WhirPrefixCongruence.logs q eq,
    WhirPrefixCongruence.cache_same q eq]
  have ok := not_not.mp (fun h => ready (.inl h) : ¬ ¬ (Stable (step k) s q pr ctx
    (selectors pr a) u ∧ ¬ Collision (cache (step k) s q u)))
  exact he u out ok.1 ok.2

end
end FormalProof4FHE.HasteBoots.WhirHonestWideChecks

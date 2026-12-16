module
public import FormalProof4FHE.HasteBoots.WhirHonestStoppedQuery
public import FormalProof4FHE.HasteBoots.WhirRoundRecovery

@[expose] public section
/-! A single selected auxiliary opening. The claim and key may use the
entire stopped history and cache. The opening itself can arrive later. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStoppedRecovery
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirSharedMachine (seen)
open WhirMerkleCache (cache cut cut_le adaptive_bound)
open WhirRoundBinding (Claim pool pool_bound stable checked data)
open WhirRoundExposure (Pick indices)
open WhirHonestStoppedQuery (read charge)
open WhirRoundFold (passing bits dimensions)
open WhirRoundProximity (Replay recorded minimum recovered)
open WhirRoundRecovery (cutoff cutoff_eq rate)
open WhirRoundCertificate (cost)
open WhirRoundGuarantee (Limits)
open scoped Classical
noncomputable section

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S)
    (stop : ℕ → ((S ⊕ A) × List Observation) → Prop) (q : ℕ)
    (i : Fin 4) (claim : Pick S A (Claim i))

def breach := {w : World | ¬ stable (read step start stop q claim w).source
  (cache step start (cut step start stop q w) w) (cache step start q w)}

theorem guard : law (breach step start stop q i claim) ≤ cost q := by
  let protect := fun h c => pool (claim h c).source c
  refine (measure_mono ?_).trans (adaptive_bound step start protect stop q (5*2^16)
    (fun _ => pool_bound _ _))
  intro w bad
  by_contra ok
  exact bad ⟨fun h => ok (.inl h),fun h => ok (.inr h)⟩

variable (t : Limits) (key : Pick S A Input) (trace : Replay i)

def enough (w : World) :=
  let j := cut step start stop q w
  let a := read step start stop q claim w
  let x := read step start stop q key w
  let final := cache step start q w
  let y := data a final
  seen step x j start w = false →
    checked a final (indices (bits i) (t i) x w) → minimum i ≤ (passing i y).card

def risk (q : ℕ) (t : Limits) (i : Fin 4) :=
  (q : ENNReal) * (1 / 2^189) + (cost q + rate t i)

theorem sampled :
    law {w | ¬ enough step start stop q i claim t key w} ≤ cost q + rate t i := by
  let good := fun h c => passing i (data (claim h c) c)
  have sample := charge step start stop q (bits i) (t i) key good
    ((Nat.le_add_right _ _).trans (dimensions i).2.1) (rate t i)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (guard step start stop q i claim) sample))
  intro w bad
  by_contra outside
  apply bad
  unfold enough
  intro j a x final y unseen opened
  have le : WhirCacheAgreement.Extends (cache step start j w) final := by
    intro k d h
    rw [WhirMerkleCache.cache_eq] at h
    exact (WhirMerkleCache.cache_eq _ _ _ _ _ _).mpr
      ⟨WhirMerkleCache.prefix_seen step start (cut_le step start stop q w) w k h.1,h.2⟩
  have safe : stable a.source (cache step start j w) final :=
    Classical.byContradiction fun no => outside (.inl no)
  have eq : y = data a (cache step start j w) := by
    unfold y data
    rw [WhirRoundBinding.same a.source le safe]
  by_contra! few
  apply outside
  right
  refine ⟨unseen,?_,WhirRoundBinding.pass a le safe opened⟩
  change (((passing i (data a (cache step start j w))).card : ENNReal) / 2^bits i)^(t i) ≤ _
  rw [← eq]
  rw [← cutoff_eq] at few
  exact pow_le_pow_left₀ zero_le
    (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.le_of_lt_succ few)) _) _

def succeeds (w : World) :=
  let j := cut step start stop q w
  let a := read step start stop q claim w
  let x := read step start stop q key w
  let final := cache step start q w
  let y := data a final
  seen step x j start w = false →
    recorded i y trace step start q w →
    checked a final (indices (bits i) (t i) x w) → recovered i y

theorem one :
    law {w | ¬ succeeds step start stop q i claim t key trace w} ≤ risk q t i := by
  obtain ⟨exc,sz,recover⟩ := WhirRoundProximity.recover i trace step start q
  refine (measure_mono ?_).trans ((measure_union_le exc _).trans
    (add_le_add sz (sampled step start stop q i claim t key)))
  intro w bad
  by_contra outside
  have h : enough step start stop q i claim t key w :=
    Classical.byContradiction fun no => outside (.inr no)
  apply bad
  intro unseen earlier opened
  exact recover w (fun e => outside (.inl e)) _ earlier (h unseen opened)

end
end FormalProof4FHE.HasteBoots.WhirHonestStoppedRecovery

module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkCurve
public import FormalProof4FHE.HasteBoots.WhirHonestWideChain

@[expose] public section
/-! Use the quadratic prefix bound on short histories and the first-failure
bound on long histories, without changing the exception event. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkRecovery
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirGroundQueries (answer)
open WhirHonestJointPlan (Setup program)
open WhirHonestJointOod (fixed)
open WhirHonestWideChecks (lost folds)
open WhirRepresentative (step Geometry)
open WhirSeedPrefix (risk)
open NativeRootMessage (Digest)
open WhirCausalTrace (selectors)
noncomputable section

def prefixCost (q : ℕ) := min (risk q 32 + risk q 32) ((q : ENNReal) / 2^128 * (4/5))

def recovery (q : ℕ) := (9 * WhirCacheAgreement.risk q + WhirCacheAgreement.risk q) + prefixCost q

def overhead (q : ℕ) := ((recovery q + WhirCausalOod.loss q) + folds q) + WhirCausalSafety.loss q

variable {n m k g : ℕ} [NeZero k] {X : Type} (pre : OracleProgram.Program X)
    (choose : X → Setup n m k g) (pr ctx : Digest) (q : ℕ) (z : Geometry g)

theorem recover (hi : q ≤ 2^128 + 2^120) : law (lost pre choose pr ctx q z) ≤ recovery q := by
  let p := program pre (fixed choose z) pr ctx q
  let d := selectors pr (choose (answer pre (fun _ => 0))).pub
  obtain ⟨e,sz,ok⟩ := WhirKeyCache.simultaneous (step k) p q pr ctx d
  have col := (WhirFirstCache.collision (step k) p q).trans (WhirFirstCache.smaller q)
  refine (measure_union_le _ _).trans (add_le_add ?_ (le_min
    (WhirSeedPrefix.bound (step k) p q 32 le_rfl) (WhirHonestWorkCurve.bounded (step k) p q hi)))
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add sz col))
  intro w bad
  by_cases h : w ∈ e
  · exact .inl h
  · right
    by_contra clean
    exact bad ⟨fun x hx => WhirKeyCache.same pr ctx d (ok w h x hx),clean⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkRecovery

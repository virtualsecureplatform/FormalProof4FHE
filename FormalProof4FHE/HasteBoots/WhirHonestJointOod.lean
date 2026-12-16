module
public import FormalProof4FHE.HasteBoots.WhirHonestJointSamples

@[expose] public section
/-! Charge all three out-of-domain checks on the combined history.
The geometry is fixed and the circuit and proof can depend on preparation. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestJointOod
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program run)
open WhirGroundQueries (answer)
open WhirHonestJointPlan (Setup program joined execution)
open WhirHonestAdaptiveRounds (Plan start reached cfg)
open WhirSharedMachine (shared)
open WhirRepresentative (step Geometry final)
open WhirCausalOod (Checks Bound unique round_ok)
open WhirForkExecution (split returned)
noncomputable section

variable {n m k g : ℕ} [NeZero k] {X : Type} (pre : Program X)
    (choose : X → Setup n m k g) (pr ctx : Digest) (q : ℕ) (z : Geometry g)

def fixed (x : X) : Setup n m k g := {choose x with z := z}

def good (v : Plan n m k g) (u : World) :=
  ∀ a p o tr, reached v u a p o tr →
    Checks v.q v.pub.ctx (cfg v) (final v.z v.pr v.pub v.q v.fuel v.init u) p.proof tr

open WhirRepresentative (setup empty response)
open WhirGoldFour (K)
open WhirForkPath (Public)
open WhirForkVerifier (stage inst)

private theorem same_run (pub other : Public n m k) (fuel : ℕ) (a : WhirAuxFork.Parent)
    (p : WhirForkVerifier.Wire k) (o : WhirForkVerifier.Output k) :
    WhirRepresentative.run pr pub q fuel (empty z) a p o =
      let data := stage pub a p o.batch o.lin o.fold
      WhirContinuation.program (setup pr other q (empty z)) fuel (inst pub a p data o.beta)
        data o.beta o.eta o.post p.proof o.table := by
  have p0 : (setup pr pub q (empty z)).first.profile = (setup pr other q (empty z)).first.profile :=
    Eq.trans (b := pr) rfl rfl
  have w0 : (setup pr pub q (empty z)).first.w = (setup pr other q (empty z)).first.w := Eq.trans (b := z.w) rfl rfl
  have p1 : (setup pr pub q (empty z)).second.profile = (setup pr other q (empty z)).second.profile :=
    Eq.trans (b := pr) rfl rfl
  have w1 : (setup pr pub q (empty z)).second.w = (setup pr other q (empty z)).second.w := congrArg (fun x : K => x*x) w0
  have p2 : (setup pr pub q (empty z)).third.profile = (setup pr other q (empty z)).third.profile :=
    Eq.trans (b := pr) rfl rfl
  have w2 : (setup pr pub q (empty z)).third.w = (setup pr other q (empty z)).third.w := congrArg (fun x => x*x) w1
  have p3 : (setup pr pub q (empty z)).last.profile = (setup pr other q (empty z)).last.profile :=
    Eq.trans (b := pr) rfl rfl
  have w3 : (setup pr pub q (empty z)).last.w = (setup pr other q (empty z)).last.w := congrArg (fun x => x*x) w2
  simp only [WhirRepresentative.run,WhirContinuation.program,WhirContinuation.one,WhirContinuation.two,
    WhirContinuation.three,WhirContinuation.finalWeights,WhirProofLoop.roundProgram,
    WhirProofLoop.saved,WhirProofLoop.shift,WhirProofLoop.startResponse,
    response q w1,response q w2,p0,p1,p2,p3,w0,w1,w2,w3]

private theorem sources {S R : Type} (l r : WhirFinalPath.Setup S R q g)
    (eq : l.w = r.w) (c : WhirMultiProof.Cache)
    (p : WhirProofLoop.Proof) (tr : WhirContinuation.Trace) :
    Checks q ctx (WhirFinalPath.Setup.build q l) c p tr =
      Checks q ctx (WhirFinalPath.Setup.build q r) c p tr := by
  cases l
  cases r
  cases eq
  rfl

private theorem same_checks (pub other : Public n m k) (c : WhirMultiProof.Cache)
    (p : WhirProofLoop.Proof) (tr : WhirContinuation.Trace) :
    Checks q ctx (setup pr pub q (empty z)) c p tr =
      Checks q ctx (setup pr other q (empty z)) c p tr := by
  unfold setup
  apply sources
  exact Eq.trans (b := z.w) rfl rfl

theorem machine (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ 1 / 2^132 ∧ ∀ u ∉ exc,
      good (joined pre (fixed choose z) pr ctx q (answer pre u)) u := by
  let other := (choose (answer pre (fun _ => 0))).pub
  let s := program pre (fixed choose z) pr ctx q
  obtain ⟨e,se,ok⟩ := WhirCausalOod.continuation (step k) s q ctx (setup pr other q (empty z))
  refine ⟨e,se.trans (WhirCausalOod.numeric q hq),?_⟩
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

private theorem combine {V : Type} (f : World → V) (risk : V → Set World)
    (cap pass check : V → World → Prop)
    (lim : ∀ u, cap (f u) u)
    (size : law {u | u ∈ risk (f u)} ≤ 1 / 2^369 + 1 / 2^163)
    (tests : ∃ e : Set World, law e ≤ WhirHonestAdaptiveRounds.price q g ∧
      ∀ u ∉ e, let v := f u; u ∉ risk v → cap v u → pass v u)
    (points : ∃ e : Set World, law e ≤ 1 / 2^132 ∧ ∀ u ∉ e, check (f u) u) :
    ∃ e : Set World, law e ≤ WhirCausalQueries.cost q g ∧
      ∀ u ∉ e, pass (f u) u ∧ check (f u) u := by
  obtain ⟨e,se,he⟩ := tests
  obtain ⟨b,sb,hb⟩ := points
  refine ⟨(b ∪ {u | u ∈ risk (f u)}) ∪ e, (measure_union_le _ _).trans (add_le_add ?_ se),?_⟩
  · have overhead := WhirCausalQueries.overhead
    rw [zero_add] at overhead
    have small : 1 / (2 : ENNReal)^132 ≤ 1 / 2^131 :=
      ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by decide : 131 ≤ 132)) _
    exact (measure_union_le _ _).trans ((add_le_add (sb.trans small) size).trans overhead)
  intro u out
  exact ⟨he u (fun h => out (.inr h)) (fun h => out (.inl (.inr h))) (lim u),
    hb u (fun h => out (.inl (.inl h)))⟩

theorem together (sep : WhirHonestNonceScope.Separated pre) (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ WhirCausalQueries.cost q g ∧ ∀ u ∉ exc,
      let v := joined pre (fixed choose z) pr ctx q (answer pre u)
      WhirHonestAdaptiveRounds.sound v u ∧ good v u := by
  let pick := joined pre (fixed choose z) pr ctx q
  refine combine q (fun u => pick (answer pre u)) WhirHonestAdaptiveRounds.residual
    (fun v => WhirHonestAdaptiveRounds.capped v q) WhirHonestAdaptiveRounds.sound good ?_
    (WhirHonestJointPlan.reconstruction pre (fixed choose z) pr ctx q hq)
    (WhirHonestAdaptiveRounds.machine pre pick sep q) (machine pre choose pr ctx q z hq)
  intro u
  let v := pick (answer pre u)
  exact WhirCausalQueries.within_all v.pr v.pub v.z v.q v.fuel v.init u

end
end FormalProof4FHE.HasteBoots.WhirHonestJointOod

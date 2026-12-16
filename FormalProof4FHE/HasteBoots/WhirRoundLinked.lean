module
public import FormalProof4FHE.HasteBoots.WhirRoundSampled
public import FormalProof4FHE.HasteBoots.WhirRoundFinal

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundLinked
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (history)
open WhirStoppedCache (frozenCache)
open WhirMerkleCache (cache)
open WhirRoundBinding (Source Claim data)
open WhirRoundFold (bits lanesLog root degreeLog)
open WhirRoundProximity (recovered)
open WhirRoundSampled (Target enough risk)
open WhirRoundOrigins (initial first previous later)
open WhirProofLoop (Record challenges)
open WhirForkExecution (Passed split returned)
open WhirForkVerifier (Wire Output verify)
open WhirAuxFork (Parent)
open WhirForkPath (Public)
open WhirContinuation (Trace program)
open WhirOodBinding (Auxiliary)
open WhirProofRounds (Message Reply Opening)
open WhirCosetEvaluation (domain inverses powEval)
open scoped Classical
noncomputable section

structure Targets where
  first : Target
  second : Target
  third : Target

def answer (i : Fin 4) (op : Opening (lanesLog i)) (r : Record (lanesLog i))
    (rep : Reply) (l : Fin (2^bits i)) :=
  WhirCosetFold.fold (inverses (root i) (lanesLog i) l) (lanesLog i)
    (fun k => WhirMultiProof.extValue (WhirProofRounds.values op rep.queries.unique l.val k))
    (challenges r)

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)
    (pr : Digest) {n m k g : ℕ} [NeZero k]

def link (u : World) (i : Fin 4) (t : ℕ) (target : Target) (s : Source i)
    (r : Record (lanesLog i)) (m : Message) (rep : Reply) (response : Fin (2^bits i) → K) :=
  let x := WhirJointQueries.queryInput rep.queries.seed m.nonce t
  let f := target x (frozenCache step start q x u)
  (∀ j ∈ rep.queries.unique, ∃ l : Fin (2^bits i), l.val = j ∧ response l =
    powEval (degreeLog i) f (domain (root i ^ (2^lanesLog i)) (bits i) l)) →
  recovered i (data (Claim.mk s (challenges r) f) (cache step start q u))

variable (aux : Auxiliary S A q g) (pub : Public n m k) (targets : Targets)

def sound (u : World) :=
  ∀ (parent : Parent) (wire : Wire k) (fuel : ℕ) (o : Output k) (tr : Trace),
    let d := WhirForkVerifier.stage pub parent wire o.batch o.lin o.fold
    let inst := WhirForkVerifier.inst pub parent wire d o.beta
    let p := wire.proof
    let log := (history step q start u).2
    let js := tr.first.reply.queries.unique
    Passed u log (verify pr pub parent wire fuel) o →
    Passed u log (program aux fuel inst d o.beta o.eta o.post p o.table) tr →
    link step start q u 0 106 targets.first (.base inst.commitments inst.maskRoot o.eta)
      tr.first.trace p.initial.msg tr.first.reply
      (WhirOpeningRows.value (root 0) o.eta (challenges tr.first.trace)
        (p.firstPath.blocks js) (p.firstPath.mask js)) ∧
    link step start q u 1 78 targets.second (.extension 1 pub.ctx p.initial.msg.nextRoot)
      tr.second.trace p.second.msg tr.second.reply (answer 1 p.secondPath tr.second.trace tr.second.reply) ∧
    link step start q u 2 47 targets.third (.extension 2 pub.ctx p.second.msg.nextRoot)
      tr.third.trace p.third.msg tr.third.reply (answer 2 p.thirdPath tr.third.trace tr.third.reply) ∧
    recovered 3 (data (WhirRoundTerminal.claim ⟨pub.ctx,p.third.msg.nextRoot,challenges tr.last⟩
      (WhirProofRounds.target p.final)) (cache step start q u))

def price := (1 / 2^139 : ENNReal) + (risk q 0 106 (WhirCacheAgreement.risk q) +
  (risk q 1 78 0 + (risk q 2 47 0 + 1 / 2^71)))

def within (m : ℕ) (u : World) :=
  ∀ t ∈ [106,78,47,34], WhirHonestRankedQueries.count step start q t u ≤ m

def rankedPrice (m : ℕ) (last : ENNReal) := (1 / 2^139 : ENNReal) +
  (WhirRoundSampled.rankedRisk q 0 106 m (WhirCacheAgreement.risk q) +
  (WhirRoundSampled.rankedRisk q 1 78 m 0 + (WhirRoundSampled.rankedRisk q 2 47 m 0 + last)))

set_option maxHeartbeats 800000 in
private theorem combine (generator : aux.last.w = root 3) (hq : q ≤ 2^46)
    (m : ℕ) (last : ENNReal)
    (d : law {u | WhirHonestRankedQueries.count step start q 34 u ≤ m ∧
      ¬ WhirRoundFinal.sound step start q aux.third.profile aux.last.profile pub.ctx 34 u} ≤ last) :
    law {u | within step start q m u ∧ ¬ sound step start q pr aux pub targets u} ≤
      rankedPrice q m last := by
  have folds := WhirRoundExecuted.simultaneous step start q pr aux pub hq
  have a := WhirRoundSampled.ranked step start q aux.first.profile 0 106 targets.first m
    (first step start q pr) (by decide)
  have b := WhirRoundSampled.ranked step start q aux.second.profile 1 78 targets.second m
    (later step start q aux.first.profile pub.ctx 1 0 106) (by decide)
  have c := WhirRoundSampled.ranked step start q aux.third.profile 2 47 targets.third m
    (later step start q aux.second.profile pub.ctx 2 1 78) (by decide)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add folds
    ((measure_union_le _ _).trans (add_le_add a ((measure_union_le _ _).trans
      (add_le_add b ((measure_union_le _ _).trans (add_le_add c d))))))))
  rintro u ⟨cap,fail⟩
  by_contra outside
  have good : WhirRoundExecuted.all step start q pr aux pub u :=
    Classical.byContradiction fun h => outside (.inl h)
  have ha : enough step start q aux.first.profile 0 106 targets.first
      (initial step start q pr) u :=
    Classical.byContradiction fun h => outside (.inr (.inl ⟨cap 106 (by decide),h⟩))
  have hb : enough step start q aux.second.profile 1 78 targets.second
      (previous step start q aux.first.profile pub.ctx 1 0 106) u :=
    Classical.byContradiction fun h => outside (.inr (.inr (.inl ⟨cap 78 (by decide),h⟩)))
  have hc : enough step start q aux.third.profile 2 47 targets.third
      (previous step start q aux.second.profile pub.ctx 2 1 78) u :=
    Classical.byContradiction fun h => outside (.inr (.inr (.inr (.inl ⟨cap 47 (by decide),h⟩))))
  apply fail
  intro parent wire fuel o tr batch inst p log js verified passed
  obtain ⟨one,two,three,_⟩ := good parent wire fuel o tr verified passed
  have final := passed
  obtain ⟨acc⟩ := WhirForkVerifier.replay pr pub parent wire step start q verified
  have init := WhirRoundExecuted.prepared step start q pr verified
  obtain ⟨x,hx,rest⟩ := split passed
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨z,hz,rest⟩ := split rest
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨xs,rx,rest⟩ := split hx
  obtain ⟨xr,ex,rest⟩ := split rest
  obtain ⟨_,ox,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨ys,ry,rest⟩ := split hy
  obtain ⟨yr,ey,rest⟩ := split rest
  obtain ⟨_,oy,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨zs,rz,rest⟩ := split hz
  obtain ⟨zr,ez,rest⟩ := split rest
  obtain ⟨_,oz,ret⟩ := split rest
  obtain rfl := returned ret
  refine ⟨?_,?_,?_,?_⟩
  · intro hit
    exact one _ (ha fuel g _ _ _ xs _ xr _ rx ex init
      ⟨_,⟨_,_,_,_,WhirProofProgram.base_ok step start q u acc.prepared ox,rfl⟩,hit⟩)
  · intro hit
    exact two _ (hb fuel g _ _ _ ys _ yr _ ry ey ⟨fuel,15,g,_,_,xr,ex,rfl,rfl⟩
      ⟨_,⟨_,_,WhirProofRounds.auth step start q u oy,rfl⟩,hit⟩)
  · intro hit
    exact three _ (hc fuel g _ _ _ zs _ zr _ rz ez ⟨fuel,13,g,_,_,yr,ey,rfl,rfl⟩
      ⟨_,⟨_,_,WhirProofRounds.auth step start q u oz,rfl⟩,hit⟩)
  · by_contra bad
    exact outside (.inr (.inr (.inr (.inr
      ⟨cap 34 (by decide),WhirRoundFinal.project step start q pub.ctx aux generator
        ⟨inst,fuel,batch,o.beta,o.eta,o.post,p,o.table,_,rfl,final,bad⟩⟩))))

theorem ranked (generator : aux.last.w = root 3) (hq : q ≤ 2^46) (m : ℕ) :
    law {u | within step start q m u ∧ ¬ sound step start q pr aux pub targets u} ≤
      rankedPrice q m (WhirRoundFinal.rankedRisk q 34 m) :=
  combine step start q pr aux pub targets generator hq m _
    (WhirRoundFinal.ranked step start q aux.third.profile aux.last.profile pub.ctx 34 m (by decide))

theorem bound (generator : aux.last.w = root 3) (hq : q ≤ 2^46) :
    law {u | ¬ sound step start q pr aux pub targets u} ≤ price q := by
  refine (measure_mono ?_).trans (combine step start q pr aux pub targets generator hq (q+1)
    (1 / 2^71) ((measure_mono ?_).trans
      (WhirRoundFinal.current step start q aux.third.profile aux.last.profile pub.ctx hq)))
  · exact fun u h => ⟨fun t _ => (WhirHonestRankedQueries.count_le step start q t u).trans
      (Nat.le_succ _),h⟩
  · exact fun _ h => h.2

open WhirRoundRecovery (raw rate)

theorem monotone (hq : q ≤ 2^46) : price q ≤ price (2^46) := by
  unfold price risk WhirRoundCertificate.cost WhirCacheAgreement.risk
  gcongr

def exactCost (i : Fin 4) (t : ℕ) : ℚ :=
  lanesLog i * (2^46 * (2^46 * (2^46 / 2^512))) +
    (2^46 + 1) * (2^46 * (2^46 / 2^512) + raw (fun _ => t) i)

set_option exponentiation.threshold 600 in
theorem real_cost (i : Fin 4) (t : ℕ) (r : ENNReal) (fin : r ≠ ⊤) :
    (risk (2^46) i t r).toReal = r.toReal + (exactCost i t : ℝ) := by
  unfold risk WhirRoundCertificate.cost WhirCacheAgreement.risk rate exactCost raw
  rw [max_eq_left (by decide : 5 * 2^16 ≤ 2^46),max_eq_left (by decide : 2^16 ≤ 2^46)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
  push_cast
  norm_num

set_option maxHeartbeats 1000000 in
theorem numeric (hq : q ≤ 2^46) : price q ≤ 1 / 2^67 := by
  refine (monotone q hq).trans ?_
  have h : (1 / 2^139 : ℚ) + ((2^46 * (2^46 * (2^46 / 2^512)) + exactCost 0 106) +
      (exactCost 1 78 + (exactCost 2 47 + 1 / 2^71))) ≤ 1 / 2^67 := by decide +kernel
  have r := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at r
  unfold price
  have finite (i : Fin 4) (t : ℕ) (x : ENNReal) (hx : x ≠ ⊤) :
      risk (2^46) i t x ≠ ⊤ := by
    unfold risk WhirRoundCertificate.cost WhirCacheAgreement.risk rate
    finiteness
  have fc : WhirCacheAgreement.risk (2^46) ≠ ⊤ := by unfold WhirCacheAgreement.risk; finiteness
  have fa := finite 0 106 _ fc
  have fb := finite 1 78 0 (by simp)
  have fd := finite 2 47 0 (by simp)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,real_cost,ENNReal.toReal_zero,zero_add,
    ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  unfold WhirCacheAgreement.risk
  rw [max_eq_left (by decide : 2^16 ≤ 2^46)]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat,Nat.cast_pow,Nat.cast_ofNat] using r

theorem current (generator : aux.last.w = root 3) (hq : q ≤ 2^46) :
    law {u | ¬ sound step start q pr aux pub targets u} ≤ 1 / 2^67 :=
  (bound step start q pr aux pub targets generator hq).trans (numeric q hq)

end
end FormalProof4FHE.HasteBoots.WhirRoundLinked

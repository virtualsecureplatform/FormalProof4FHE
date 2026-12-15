module
public import FormalProof4FHE.HasteBoots.WhirRoundOrigins
public import FormalProof4FHE.HasteBoots.WhirContinuation

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundExecuted
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (history)
open WhirMerkleCache (cache)
open WhirRoundBinding (Source Claim data)
open WhirRoundFold (passing lanesLog)
open WhirRoundProximity (minimum recovered)
open WhirRoundSources (risk recover)
open WhirRoundOrigins (initial first later)
open WhirProofLoop (Record challenges)
open WhirForkExecution (Passed split sampled returned)
open WhirForkVerifier (Wire Output verify)
open WhirAuxFork (Parent)
open WhirForkPath (Public)
open WhirContinuation (Trace program)
open WhirOodBinding (Auxiliary)
open scoped Classical
noncomputable section

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)
    (pr : Digest) {n m k g : ℕ} [NeZero k]

theorem prepared {pub : Public n m k} {parent : Parent} {wire : Wire k} {u : World}
    {fuel : ℕ} {o : Output k}
    (ok : Passed u (history step q start u).2 (verify pr pub parent wire fuel) o) :
    initial step start q pr u o.post
      (.base (WhirForkCache.commits pub.ctx parent) wire.root o.eta) := by
  obtain ⟨_,_,rest⟩ := split ok
  obtain ⟨lin,_,rest⟩ := split rest
  obtain ⟨checked,_,rest⟩ := split rest
  obtain ⟨fold,_,rest⟩ := split rest
  obtain ⟨beta,_,rest⟩ := split rest
  obtain ⟨table,h,rest⟩ := split rest
  obtain ⟨eta,he,ret⟩ := split rest
  obtain rfl := returned ret
  let d := WhirForkVerifier.stage pub parent wire checked.2 lin.2 fold.2
  exact ⟨WhirForkVerifier.inst pub parent wire d beta.2,_,eta.2,
    ⟨table,beta.1,(WhirProofProgram.prepare_ok step start q u h).1,rfl⟩,sampled pr fuel he,rfl⟩

def recovers (u : World) (i : Fin 4) (s : Source i) (r : Record (lanesLog i)) :=
  ∀ target, let y := data (Claim.mk s (challenges r) target) (cache step start q u)
            minimum i ≤ (passing i y).card → recovered i y

def all (aux : Auxiliary S A q g) (pub : Public n m k) (u : World) :=
  ∀ (parent : Parent) (wire : Wire k) (fuel : ℕ) (o : Output k) (tr : Trace),
    let d := WhirForkVerifier.stage pub parent wire o.batch o.lin o.fold
    let inst := WhirForkVerifier.inst pub parent wire d o.beta
    let p := wire.proof
    let log := (history step q start u).2
    Passed u log (verify pr pub parent wire fuel) o →
    Passed u log (program aux fuel inst d o.beta o.eta o.post p o.table) tr →
    recovers step start q u 0 (.base inst.commitments inst.maskRoot o.eta) tr.first.trace ∧
    recovers step start q u 1 (.extension 1 pub.ctx p.initial.msg.nextRoot) tr.second.trace ∧
    recovers step start q u 2 (.extension 2 pub.ctx p.second.msg.nextRoot) tr.third.trace ∧
    recovers step start q u 3 (.extension 3 pub.ctx p.third.msg.nextRoot) tr.last

def total := risk q 0 (WhirCacheAgreement.risk q) +
  (risk q 1 0 + (risk q 2 0 + risk q 3 0))

theorem bound (aux : Auxiliary S A q g) (pub : Public n m k) :
    law {u | ¬ all step start q pr aux pub u} ≤ total q := by
  obtain ⟨a,sa,ha⟩ := recover step start q 0 aux.first.profile (first step start q pr)
  obtain ⟨b,sb,hb⟩ := recover step start q 1 aux.second.profile
    (later step start q aux.first.profile pub.ctx 1 0 106)
  obtain ⟨c,sc,hc⟩ := recover step start q 2 aux.third.profile
    (later step start q aux.second.profile pub.ctx 2 1 78)
  obtain ⟨d,sd,hd⟩ := recover step start q 3 aux.last.profile
    (later step start q aux.third.profile pub.ctx 3 2 47)
  refine (measure_mono ?_).trans ((measure_union_le a _).trans (add_le_add sa
    ((measure_union_le b _).trans (add_le_add sb ((measure_union_le c d).trans
      (add_le_add sc sd))))))
  intro u failure
  by_contra outside
  apply failure
  intro parent wire fuel o tr batch inst p log verified passed
  have init := prepared step start q pr verified
  obtain ⟨x,hx,rest⟩ := split passed
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨z,hz,rest⟩ := split rest
  obtain ⟨r,run,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨xs,rx,rest⟩ := split hx
  obtain ⟨xr,ex,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨ys,ry,rest⟩ := split hy
  obtain ⟨yr,ey,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨zs,rz,rest⟩ := split hz
  obtain ⟨zr,ez,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  exact ⟨fun t => ha u (fun h => outside (.inl h)) fuel _ _ _ xs _ t rx init,
    fun t => hb u (fun h => outside (.inr (.inl h))) fuel _ _ _ ys _ t ry
      ⟨fuel,15,g,_,_,xr,ex,rfl,rfl⟩,
    fun t => hc u (fun h => outside (.inr (.inr (.inl h)))) fuel _ _ _ zs _ t rz
      ⟨fuel,13,g,_,_,yr,ey,rfl,rfl⟩,
    fun t => hd u (fun h => outside (.inr (.inr (.inr h)))) fuel _ _ _ r _ t run
      ⟨fuel,12,g,_,_,zr,ez,rfl,rfl⟩⟩

theorem total_eq :
    total q = 9 * ((q : ENNReal) * (1 / 2^189) + WhirRoundSources.binding q +
      WhirCacheAgreement.risk q) := by
  simp only [total,risk,show lanesLog 0 = 2 from rfl,show lanesLog 1 = 3 from rfl,
    show lanesLog 2 = 3 from rfl,show lanesLog 3 = 1 from rfl,WhirRoundCascade.budget]
  ring

set_option exponentiation.threshold 600 in
theorem numeric (hq : q ≤ 2^46) : total q ≤ 1 / 2^139 := by
  have mono : total q ≤ total (2^46) := by
    rw [total_eq,total_eq]
    unfold WhirRoundSources.binding WhirRoundCertificate.cost WhirCacheAgreement.risk
    gcongr
  refine mono.trans ?_
  rw [total_eq]
  unfold WhirRoundSources.binding WhirRoundCertificate.cost WhirCacheAgreement.risk
  rw [max_eq_left (by decide : 5 * 2^16 ≤ 2^46),max_eq_left (by decide : 2^16 ≤ 2^46)]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
  norm_num

theorem simultaneous (aux : Auxiliary S A q g) (pub : Public n m k) (hq : q ≤ 2^46) :
    law {u | ¬ all step start q pr aux pub u} ≤ 1 / 2^139 :=
  (bound step start q pr aux pub).trans (numeric q hq)

end
end FormalProof4FHE.HasteBoots.WhirRoundExecuted

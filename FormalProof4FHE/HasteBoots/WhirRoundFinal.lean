module
public import FormalProof4FHE.HasteBoots.WhirRoundAlpha
public import FormalProof4FHE.HasteBoots.WhirContinuation

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundFinal
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirForkExecution (Passed split returned)
open WhirRoundTerminal (Context claim key program restore checks polynomial decode)
open WhirRoundUnpack (terminalPost terminalPost_key tree trim)
open WhirRoundBinding (data)
open WhirRoundFold (root)
open WhirRoundProximity (recovered limit)
open WhirSharedSumcheck (alphaTag)
open WhirSharedMachine (history)
open WhirMerkleCache (cache)
open WhirStoppedCache (frozenCache)
open WhirProofRounds (Message Reply exchange Final target)
open WhirProofLoop (execute post challenges Record)
open WhirPublicRounds (Poly frame)
open WhirRowReplay (stride)
open WhirRootReader (digest)
open WhirGoldFour (K)
open scoped Classical
noncomputable section

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)
    (prev pr ctx : Digest)

def reader (t : ℕ) (x : Input) (old : WhirMultiProof.Cache) : Context :=
  let out := terminalPost t x
  ⟨ctx,tree prev (trim out (stride pr alphaTag)),fun _ => WhirRoundReceipt.scalar old (digest out)⟩

def sound (t : ℕ) (u : World) :=
  ∀ (fuel g : ℕ) (msg : Message) (pre : Input) (reply : Reply) (polys : Fin 1 → Poly)
    (sigma : K) (r : Record 1) (p : Final) (weight : ℕ → K) (s : K),
    let log := (history step q start u).2
    let c : Context := ⟨ctx,msg.nextRoot,challenges r⟩
    let tr : Transcript := ⟨post 1 r reply.post,pr⟩
    Passed u log (exchange prev 2 fuel 12 47 g msg pre) reply →
    Passed u log (execute pr 3 fuel 1 polys 0 reply.post sigma) r →
    Passed u log (program t c tr p g weight s) () →
    recovered 3 (data (claim c (target p)) (cache step start q u))

theorem bound (t : ℕ) (pos : 0 < t) :
    law {u | ¬ sound step start q prev pr ctx t u} ≤
      WhirRoundRecovery.risk q (fun _ => t) 3 + 2 * WhirCacheAgreement.risk q := by
  obtain ⟨exc,sz,ok⟩ := WhirRoundAlpha.recover step start q prev pr ctx
  obtain ⟨d,sd,held⟩ := WhirRoundReceipt.protect step start q
    (fun x => digest (terminalPost t x)) 0 (by decide)
  let read := reader prev pr ctx t
  have query := WhirRoundCertificate.boundAt step start q (fun _ _ => []) 3
    (restore read t) (limit 3) t (WhirRoundRecovery.rate (fun _ => t) 3) le_rfl
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add sz ((measure_union_le _ _).trans (add_le_add sd query))).trans ?_))
  · intro u fail
    by_contra avoid
    apply fail
    intro fuel g msg pre reply polys sigma r p weight s log c tr ex run passed
    obtain ⟨seenKey,proof⟩ := checks step start q pos passed
    have valid : WhirRoundCertificate.validAt step start q (fun _ _ => []) 3
        (restore read t) (limit 3) t u :=
      Classical.byContradiction fun no => avoid (.inr (.inr no))
    let x := key t tr p u
    have cert := valid x (.inl seenKey)
    have safe := held u (fun h => avoid (.inr (.inl h))) x seenKey
    have back : terminalPost t x = post 1 r reply.post := terminalPost_key t tr p u
    rw [back] at safe
    obtain ⟨prior,done⟩ := WhirRoundUnpack.last run
    have ht := WhirRoundUnpack.tree_eq ex (polys 0)
    have eq : read x (frozenCache step start q x u) = c := by
      dsimp only [read,reader,c]
      rw [back,prior,ht,WhirRoundReceipt.completed step start q done safe]
      apply congrArg (fun a => Context.mk ctx msg.nextRoot a)
      funext j
      exact congrArg (challenges r) (Subsingleton.elim 0 j)
    dsimp only [restore] at cert
    rw [eq,show WhirTicketReplay.polynomial (decode t x) = target p from polynomial t tr p u] at cert
    have result := ok u (fun bad => avoid (.inl bad)) _ _ (challenges r) (target p) done
    rw [ht,← WhirRoundRecovery.cutoff_eq] at result
    exact result ((cert.2 proof).2.1)
  · rw [WhirRoundRecovery.risk,two_mul]
    exact le_of_eq (by ac_rfl)

theorem numeric (hq : q ≤ 2^46) (t n : ℕ) (pos : 0 < t)
    (h : WhirRoundRecovery.price (fun _ => t) 3 + 2^46 * (1 / 2^254) ≤ 1 / 2^n) :
    law {u | ¬ sound step start q prev pr ctx t u} ≤ 1 / 2^n := by
  have extra : 2 * WhirCacheAgreement.risk q ≤ (2:ENNReal)^46 * (1 / 2^254) := by
    refine (mul_le_mul' (by norm_num : (2:ENNReal) ≤ 4) le_rfl).trans
      ((WhirCacheAgreement.numeric q (hq.trans (by decide))).trans ?_)
    exact mul_le_mul' (by exact_mod_cast hq) le_rfl
  refine (bound step start q prev pr ctx t pos).trans
    ((add_le_add (WhirRoundRecovery.monotone q _ _ hq) extra).trans ?_)
  have fin := WhirRoundRecovery.finite (fun _ => t) 3
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨fin,by finiteness⟩) (by finiteness),
    ENNReal.toReal_add fin (by finiteness),WhirRoundRecovery.real_price]
  have r := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at r
  simpa using r

theorem current (hq : q ≤ 2^46) :
    law {u | ¬ sound step start q prev pr ctx 34 u} ≤ 1 / 2^71 :=
  numeric step start q prev pr ctx hq _ _ (by decide) (by decide +kernel)

theorem strengthened (hq : q ≤ 2^46) :
    law {u | ¬ sound step start q prev pr ctx 51 u} ≤ 1 / 2^130 :=
  numeric step start q prev pr ctx hq _ _ (by decide) (by decide +kernel)

/-- Specialize the 34-query result to successful verifier continuations.
All proof messages and the initial continuation state may depend on the world. -/
theorem continuation (hq : q ≤ 2^46) {g : ℕ} (aux : WhirOodBinding.Auxiliary S A q g)
    (generator : aux.last.w = root 3) :
    law {u | ∃ (inst : WhirSharedPath.Instance) (fuel : ℕ) (d : WhirBatchBridge.Data)
      (beta eta : K) (pre : Input) (p : WhirProofLoop.Proof) (tab : WhirGroupSlots.Table)
      (out : WhirContinuation.Trace),
      inst.commitments.ctx = ctx ∧
      Passed u (history step q start u).2
        (WhirContinuation.program aux fuel inst d beta eta pre p tab) out ∧
      ¬ recovered 3 (data (claim ⟨ctx,p.third.msg.nextRoot,challenges out.last⟩
        (target p.final)) (cache step start q u))} ≤ 1 / 2^71 := by
  refine (measure_mono ?_).trans
    (current step start q aux.third.profile aux.last.profile ctx hq)
  rintro u ⟨inst,fuel,d,beta,eta,pre,p,tab,out,hctx,passed,fail⟩ valid
  obtain ⟨x,_,rest⟩ := split passed
  obtain ⟨y,_,rest⟩ := split rest
  obtain ⟨z,third,rest⟩ := split rest
  obtain ⟨r,run,rest⟩ := split rest
  obtain ⟨_,fin,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨xs,_,tail⟩ := split third
  obtain ⟨rep,ex,tail⟩ := split tail
  obtain ⟨_,_,ret⟩ := split tail
  obtain rfl := returned ret
  rw [generator,hctx] at fin
  exact fail (valid fuel g _ _ _ _ _ _ p.final _ _ ex run fin)

def concrete {g : ℕ} (setup : WhirFinalPath.Setup S A q g) :=
  WhirFinalPath.Setup.build q
    { setup with w := WhirConcreteDomain.generator, half := WhirConcreteDomain.half }

theorem concrete_root {g : ℕ} (setup : WhirFinalPath.Setup S A q g) :
    (concrete q setup).last.w = root 3 := by
  let w := WhirConcreteDomain.generator
  change ((w*w)*(w*w))*((w*w)*(w*w)) = w^8
  ring

end
end FormalProof4FHE.HasteBoots.WhirRoundFinal

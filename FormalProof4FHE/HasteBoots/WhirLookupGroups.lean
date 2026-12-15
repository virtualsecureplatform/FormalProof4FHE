module
public import FormalProof4FHE.HasteBoots.WhirDeltaTransfer

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLookupGroups
open WhirGoldFour (K)
open WhirAuxFork (Parent)
open WhirDeltaGroups (Separated)
open WhirDeltaTransfer (Receipt Source)
open WhirMultiplicity (Body Lookup prepare publicData circuit)
open WhirForkVerifier (Machine Result Wire Output pipeline stage inst)
open WhirForkExecution (Check)
open WhirGateLayout (terminal)
open WhirGateCubic (Correct)
open WhirGateLoop (result)
open WhirSharedMachine (history)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (pack)
open WhirPriorScalars (rate)
open WhirCacheAgreement (oldAt)
open WhirEtaBase (Extraction cross)
open NativeRootMessage (Digest)
open InputIndexedOracle (law World)
open MeasureTheory
noncomputable section

/-- The two lookup branches share one protected parent cache. -/
def extra (q br ks : ℕ) :=
  (WhirForkCache.budget q + WhirForkCache.budget q) + (rate q (2^33*br) + rate q (2^33*ks))

theorem numeric (q br ks : ℕ) (hq : q ≤ 2^128) (hb : br ≤ 2^16) (hk : ks ≤ 2^16) :
    extra q br ks ≤ (q : ENNReal) * (1 / 2^165) := by
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  have single (n : ℕ) (cap : n ≤ 2^16) :
      rate q (2^33*n) ≤ (q : ENNReal) * (1 / 2^167) := by
    unfold rate
    apply mul_le_mul_of_nonneg_left _ bot_le
    rw [ENNReal.div_le_iff (by positivity) (by finiteness),mul_comm (1 / 2^167 : ENNReal),
      ← mul_div_assoc,mul_one]
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
    exact_mod_cast (Nat.mul_le_mul_right (2^167) (Nat.mul_le_mul_left (2^33) cap)).trans
      (show (2^33*2^16)*2^167 ≤ WhirParameters.goldExt4Size by decide +kernel)
  have cache := WhirForkCache.numeric q hq
  refine (add_le_add (add_le_add cache cache) (add_le_add (single br hb) (single ks hk))).trans ?_
  simp only [← mul_add]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_add]

variable {n m k g : ℕ} [NeZero k] (ctx : Digest) (spec : Parent → Lookup n m k)
    (before : Check (Parent × Body k)) (pr : Digest) (q fuel : ℕ)
    (after : Parent → Wire k → Output k → Check Unit)

theorem held (w : World) (a : Parent) (p : Wire k) (o : Output k)
    (bound : WhirForkCache.Bound pr ctx OracleProgramMachine.step
      (pipeline pr (publicData ctx spec) (prepare spec before) fuel after) q w)
    (done : (history OracleProgramMachine.step q
      (pipeline pr (publicData ctx spec) (prepare spec before) fuel after) w).1 =
      .inr (some (a,p,o))) :
    let program := pipeline pr (publicData ctx spec) (prepare spec before) fuel after
    WhirCacheAgreement.All (WhirForkCache.commits ctx a)
      (oldAt OracleProgramMachine.step program q pr etaTag o.preEta w)
      (WhirMerkleCache.cache OracleProgramMachine.step program q w) := by
  intro program
  have pass := (WhirForkVerifier.segment pr (publicData ctx spec) q (prepare spec before)
    fuel after w a p o done).2.1
  obtain ⟨h⟩ := WhirForkVerifier.replay pr (publicData ctx spec) a p OracleProgramMachine.step
    program q pass
  have pref : (WhirAuxFork.child pr a w).input <+: h.path.c ++ h.path.later := by
    rw [← h.initial]
    exact (List.prefix_append _ _).trans ((WhirGateLoop.receipt h.path.first).2.trans
      ((List.prefix_append _ _).trans ((WhirGateLoop.receipt h.path.second).2.trans
        ((List.prefix_append _ _).trans ((WhirGateLoop.receipt h.path.third).2.trans
          (List.prefix_append _ _))))))
  rw [← h.key]
  exact (bound a h.forked _ _ _ _ pref h.path.fourth).2

variable (index : ℕ) (br ks : Source) (bLimit kLimit : ℕ)

theorem machine
    (markers : Fin 8 → WhirAuthenticatedChain.Slot (Machine k) (Option (Result k)))
    (cfg : WhirFinalPath.Setup (Machine k) (Option (Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        extra q bLimit kLimit ∧
      ∀ w ∉ exc, ∀ (a : Parent) (p : Wire k) (o : Output k),
        let pub := publicData ctx spec
        let program := pipeline pr pub (prepare spec before) fuel after
        let machineStep := @OracleProgramMachine.step (Option (Result k))
        (history machineStep q program w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep program q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (spec a)
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        (spec a).br.count ≤ bLimit → (spec a).ks.count ≤ kLimit →
        Receipt machineStep program q pr index br 1 w i.commitments (spec a).br →
        Receipt machineStep program q pr index ks 2 w i.commitments (spec a).ks →
        WhirForkPath.Evidence machineStep program q markers w aux i old d o.beta o.eta →
        (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
        ∃ e : Extraction (P.frame aux.first.toConfig),
          (cross e P.weights P.sent).actual = P.sent ∧
          ((terminal c (result o.batch)).bind (e.base 0) (e.base 3)).Consistent ∧
          (∀ j, (c.equations j).value (e.base 0) (e.base 3) = 0) ∧
          Correct c (e.base 0) (e.base 3) ∧
          Separated (spec a).br 1 (e.base 0) (e.base 1) ∧
          Separated (spec a).ks 2 (e.base 0) (e.base 2) := by
  let program := pipeline pr (publicData ctx spec) (prepare spec before) fuel after
  let step := @OracleProgramMachine.step (Option (Result k))
  let first := (WhirFinalPath.Setup.build q cfg).first.toConfig
  obtain ⟨e,se,he⟩ := WhirMultiplicity.machine ctx spec before pr q fuel after markers cfg hq
  obtain ⟨x,sx,hx⟩ := WhirForkCache.sound pr ctx step program q
  obtain ⟨y,sy,hy⟩ := WhirDeltaTransfer.protect step program q pr ctx index
  obtain ⟨b,sb,hb⟩ := WhirDeltaTransfer.charge step program q pr ctx index first br 1 bLimit (by decide)
  obtain ⟨l,sl,hl⟩ := WhirDeltaTransfer.charge step program q pr ctx index first ks 2 kLimit (by decide)
  refine ⟨e ∪ ((x ∪ y) ∪ (b ∪ l)),(measure_union_le _ _).trans (add_le_add se
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add sx sy))
      ((measure_union_le _ _).trans (add_le_add sb sl))))),?_⟩
  intro w out a p o pub prog st done old d i c aux P nb nk rb rk run
  obtain ⟨metadata,ext,eq,terminalOk,zero,ok,left,right⟩ :=
    he w (fun h => out (.inl h)) a p o done run
  have protectedRows := held ctx spec before pr q fuel after w a p o
    (hx w (fun h => out (.inr (.inl (.inl h))))) done
  have bound := hy w (fun h => out (.inr (.inl (.inr h))))
  let mask := WhirAuxMask.frozenMask old p.root (WhirMultiProof.extValue p.mask)
  exact ⟨metadata,ext,eq,terminalOk,zero,ok,
    hb w (fun h => out (.inr (.inr (.inl h)))) bound i.commitments _ rfl nb rb old protectedRows
      d o.beta mask ext left,
    hl w (fun h => out (.inr (.inr (.inr h)))) bound i.commitments _ rfl nk rk old protectedRows
      d o.beta mask ext right⟩

end
end FormalProof4FHE.HasteBoots.WhirLookupGroups

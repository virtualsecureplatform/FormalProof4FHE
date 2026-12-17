module
public import FormalProof4FHE.HasteBoots.WhirHonestWindowBridge
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveGates
open WhirForkGates (Env stage extend replay)
open WhirHonestScalarScope (Fresh)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open WhirGoldFour (K)
open WhirAuxFork (Parent child Observed)
open WhirForkCache (Bound commits fallback)
open WhirHonestAdaptiveBridge (charge)
open WhirLedgerTransfer (early later early_count later_count)
open WhirStageReplay (Schedule Trace values ve earlyView midView)
open WhirStageWeights (Valid Other End)
open WhirGateReplay (Layout Ordered back_back)
open WhirGateTransfer (rTag zTag testR testZ beforeR beforeZ Matches)
open WhirGateSteps (Msg Recurrence countR countZ)
open WhirGateLayout (Round)
open WhirGateLayout (book terminal valid)
open WhirGateCubic (Correct)
open WhirPriorScalars (View Ready Request back stop truncate)
open WhirSharedMachine (history shared)
open WhirSharedSumcheck (State etaTag)
open WhirAuxBatch (linTag foldTag)
open WhirCacheAgreement (oldAt)
open WhirOodBinding (Auxiliary Chain)
open WhirBatchBridge (Mask packet)
open WhirEtaBase (Extraction cross)
open WhirMultiProof (Cache mixed)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open scoped Classical
noncomputable section

variable {X : Type} (prep : OracleProgram.Program X)
    {r n m k g : ℕ} (profile ctx : Digest) (env : X → Env r n m k)
    {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (mask : Input → Cache → View (r+3) → Mask)
    (cfg : X → WhirOodBinding.Config 15 2 13 106 g)

theorem ledgerWindow (cap : ℕ)
    (threshold : ∀ x, WhirEtaCounting.initial.A ≤ (cfg x).cert.A) (guarded : Fresh prep profile) :
    ∃ exc : Set World, law exc ≤ WhirHonestWindowBridge.directLedger q cap n ∧ ∀ u ∉ exc,
      WhirHonestWindowScalar.Fits prep q cap step start u → (path prep u).length ≤ q →
      let x := answer prep u
      Bound profile ctx step start q u ∧
      ∀ a, Observed profile a u step start q →
      let s := stage ctx (env x) a
      ∀ (t : Trace profile u (history step q start u).2 s.L s.B s.C) (v : View r),
        let pe := t.c ++ t.gap''
        let old := oldAt step start q profile etaTag pe u
        let p := packet (commits ctx a) old (values profile s t v) t.beta (mask pe old (ve profile s t v))
        let b := s.book t.p (earlyView profile s v)
        let e := s.last (t.a ++ t.gap) t.z (midView profile s v)
        (child profile a u).input <+: t.p → Ready profile pe s.plan u v → Valid b e → e.rho ≠ 0 →
        WhirCacheAgreement.All (commits ctx a) old (WhirMerkleCache.cache step start q u) ∧
        ∀ state : State K, state.size = 2^15 →
          state.weight = p.weight → state.sigma = WhirAuxLinear.combine p.claims t.eta →
          WhirOodBinding.Holds ((cfg x).src (mixed p.base p.mask p.ctx t.eta)) state →
          ∃ ext : Extraction (p.frame (cfg x)),
            (cross ext p.weights p.sent).actual = p.sent ∧
            (e.bind (ext.base 0) (ext.base 3)).Consistent ∧
            ∀ i, (b.equations i).value (ext.base 0) (ext.base 3) = 0 := by

  let st := fun x => stage ctx (env x)
  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveBridge.sound prep step start q profile ctx
    (fun x => WhirStageReplay.second (st x fallback)) (fun x => WhirStageReplay.third (st x fallback))
    (fun x a => WhirStageReplay.data profile (st x a))
    (fun x a => WhirStageReplay.restore profile (st x a)) mask cfg threshold guarded
  obtain ⟨l,sl,hl⟩ := WhirHonestWindowBridge.charge prep step start q profile ctx cap cfg linTag (fun x => (env x).plan)
    (fun x a => early (st x a)) n (fun x a => early_count (st x a)) guarded
    (by unfold WhirHonestScalarFrame.later WhirHonestScalarFrame.other; decide +kernel)
  obtain ⟨f,sf,hf⟩ := charge prep step start q profile ctx cfg foldTag
    (fun x => WhirStageReplay.first (st x fallback)) (fun x a => later profile (st x a)) 5
    (fun x a => later_count profile (st x a)) guarded
    (by unfold WhirHonestScalarFrame.later WhirHonestScalarFrame.other; decide +kernel)
  refine ⟨e ∪ (l ∪ f),(measure_union_le _ _).trans (add_le_add se
    ((measure_union_le _ _).trans (add_le_add sl sf))),?_⟩
  intro u out fit le x
  obtain ⟨bound,bridge⟩ := he u (fun h => out (.inl h)) le
  refine ⟨bound,?_⟩
  intro a obs s t v pe old p b e pref ready valid nz
  have h := WhirStageReplay.replay profile s t v ready
  have opened := bridge a obs _ _ _ _ _ _ (extend pref h.prior) (extend pref h.full)
    t.stage t.batch _ _ h.beta h.eta (h.fromEta.trans (by rw [h.fromBeta]))
  change WhirCacheAgreement.All (commits ctx a) old _ ∧ _ at opened
  have fromBeta : WhirStageReplay.data profile (st x a) (t.b ++ t.gap') (WhirStageReplay.vb profile s t v) =
      values profile s t v := h.fromBeta
  rw [fromBeta] at opened
  obtain ⟨held,accept⟩ := opened
  refine ⟨held,?_⟩
  intro state sz wt sigma path
  obtain ⟨ext,eq⟩ := accept state sz wt sigma path
  have linOk := hl u (fun h => out (.inr (.inl h))) fit le bound a obs _ _ _ pref t.lin _ h.lin old held
    (values profile s t v) t.beta (mask pe old (ve profile s t v)) ext
  have foldProof := hf u (fun h => out (.inr (.inr h))) le bound a obs _ _ _ (extend pref h.mid) t.fold _ h.fold
  dsimp only [later,Fin.tail_cons,Fin.cons_zero] at foldProof
  have mid : (t.a ++ t.gap).take (st x a).L = t.p := h.mid
  rw [mid] at foldProof
  have foldOk := foldProof old held (values profile s t v) t.beta (mask pe old (ve profile s t v)) ext
  refine ⟨ext,eq,?_⟩
  exact WhirLedgerCandidates.consistent b e (s.other (t.b ++ t.gap') (back profile s.plan s.C v)) t.z t.g
    ext.base valid nz eq linOk foldOk

theorem ledger (hq : q ≤ 2^128)
    (threshold : ∀ x, WhirEtaCounting.initial.A ≤ (cfg x).cert.A) (guarded : Fresh prep profile) :
    ∃ exc : Set World, law exc ≤ WhirLedgerTransfer.budget q n ∧ ∀ u ∉ exc, (path prep u).length ≤ q →
      let x := answer prep u
      Bound profile ctx step start q u ∧
      ∀ a, Observed profile a u step start q →
      let s := stage ctx (env x) a
      ∀ (t : Trace profile u (history step q start u).2 s.L s.B s.C) (v : View r),
        let pe := t.c ++ t.gap''
        let old := oldAt step start q profile etaTag pe u
        let p := packet (commits ctx a) old (values profile s t v) t.beta (mask pe old (ve profile s t v))
        let b := s.book t.p (earlyView profile s v)
        let e := s.last (t.a ++ t.gap) t.z (midView profile s v)
        (child profile a u).input <+: t.p → Ready profile pe s.plan u v → Valid b e → e.rho ≠ 0 →
        WhirCacheAgreement.All (commits ctx a) old (WhirMerkleCache.cache step start q u) ∧
        ∀ state : State K, state.size = 2^15 →
          state.weight = p.weight → state.sigma = WhirAuxLinear.combine p.claims t.eta →
          WhirOodBinding.Holds ((cfg x).src (mixed p.base p.mask p.ctx t.eta)) state →
          ∃ ext : Extraction (p.frame (cfg x)),
            (cross ext p.weights p.sent).actual = p.sent ∧
            (e.bind (ext.base 0) (ext.base 3)).Consistent ∧
            ∀ i, (b.equations i).value (ext.base 0) (ext.base 3) = 0 := by
  obtain ⟨e,se,he⟩ := ledgerWindow prep profile ctx env step start q mask cfg q threshold guarded
  exact ⟨e,(se.trans (WhirHonestWindowBridge.directLedger_le q q n hq)).trans
    (WhirHonestWindowBridge.leLedger q n),fun w out => he w out (.inl rfl)⟩

theorem soundWindow (cap : ℕ)
    (threshold : ∀ x, WhirEtaCounting.initial.A ≤ (cfg x).cert.A) (guarded : Fresh prep profile) :
    ∃ exc : Set World, law exc ≤ WhirHonestWindowBridge.directBudget q cap n ∧ ∀ u ∉ exc,
      WhirHonestWindowScalar.Fits prep q cap step start u → (path prep u).length ≤ q →
      let x := answer prep u
      ∀ a, Observed profile a u step start q →
      let s := stage ctx (env x) a
      let d := (env x).layout a
      ∀ (tr : Trace profile u (history step q start u).2 s.L s.B s.C) (v : View r),
        let pe := tr.c ++ tr.gap''
        let old := oldAt step start q profile etaTag pe u
        let p := packet (commits ctx a) old (values profile s tr v) tr.beta (mask pe old (ve profile s tr v))
        let c := d.circuit tr.p (earlyView profile s v)
        ∀ (t : Round k) (msgs : Fin k → Msg) (claims : ℕ → K),
        (child profile a u).input <+: tr.p → Ready profile pe s.plan u v →
        s.last (tr.a ++ tr.gap) tr.z (midView profile s v) = terminal c t →
        t.rho ≠ 0 → Recurrence t msgs claims →
        Ordered profile s d u (history step q start u).2 pe t msgs →
        WhirCacheAgreement.All (commits ctx a) old (WhirMerkleCache.cache step start q u) ∧
        ∀ state : State K, state.size = 2^15 →
          state.weight = p.weight → state.sigma = WhirAuxLinear.combine p.claims tr.eta →
          WhirOodBinding.Holds ((cfg x).src (mixed p.base p.mask p.ctx tr.eta)) state →
          ∃ ext : Extraction (p.frame (cfg x)),
            (cross ext p.weights p.sent).actual = p.sent ∧
            ((terminal c t).bind (ext.base 0) (ext.base 3)).Consistent ∧
            (∀ i, (c.equations i).value (ext.base 0) (ext.base 3) = 0) ∧
            Correct c (ext.base 0) (ext.base 3) := by

  let rd := fun x a => WhirGateReplay.read profile (stage ctx (env x) a) ((env x).layout a)
  obtain ⟨e,se,he⟩ := ledgerWindow prep profile ctx env step start q mask cfg cap threshold guarded
  obtain ⟨ex,sx,hx⟩ := charge prep step start q profile ctx cfg rTag (fun x => (env x).plan)
    (fun x a pre v => testR ((rd x a).read pre v)) 1 (fun _ _ _ _ b y => countR _ _ _ b y)
    guarded (by unfold WhirHonestScalarFrame.later WhirHonestScalarFrame.other; decide +kernel)
  obtain ⟨y,sy,hy⟩ := charge prep step start q profile ctx cfg zTag (fun x => (env x).plan)
    (fun x a pre v => testZ ((rd x a).read pre v)) 3 (fun _ _ _ _ b y => countZ _ _ _ b y _ _ _)
    guarded (by unfold WhirHonestScalarFrame.later WhirHonestScalarFrame.other; decide +kernel)
  refine ⟨e ∪ (ex ∪ y),(measure_union_le _ _).trans (add_le_add se
    ((measure_union_le _ _).trans (add_le_add sx sy))),?_⟩
  intro u out fit le x
  obtain ⟨bound,h⟩ := he u (fun h => out (.inl h)) fit le
  intro a obs s d tr v pe old p c t msgs claims pref ready endEq nz run ordered
  have rc := replay profile s d ready ordered
  have st := WhirStageReplay.replay profile s tr v ready
  have lb : s.L ≤ s.B := by
    have le := (WhirStageReplay.shape profile tr.lin tr.gap).1
    have h1 := tr.lp
    have h2 := tr.lm
    rw [List.length_append] at h2
    omega
  have bc : s.B ≤ s.C := by
    have le := (WhirStageReplay.shape profile tr.fold tr.gap').1
    have h1 := tr.lm
    have h2 := tr.lb
    rw [List.length_append] at h2
    omega
  have eq : earlyView profile s v = back profile s.plan s.L v := by
    rw [earlyView,midView,back_back profile s _ lb,back_back profile s _ (lb.trans bc)]
  have full : pe.take s.L = tr.p := st.full
  rw [full,← eq] at rc

  have transfer := h a obs tr v pref ready
  change Valid (book c) (s.last (tr.a ++ tr.gap) tr.z (midView profile s v)) →
    (s.last (tr.a ++ tr.gap) tr.z (midView profile s v)).rho ≠ 0 → _ at transfer
  rw [endEq] at transfer
  obtain ⟨held,accepted⟩ := transfer (valid c t) nz
  refine ⟨held,?_⟩
  intro state sz wt sigma path
  obtain ⟨ext,eq,ok,zero⟩ := accepted state sz wt sigma path
  refine ⟨ext,eq,ok,zero,WhirGateSteps.sound c _ _ t msgs claims run ok ?_ ?_⟩
  · intro i
    obtain ⟨pre,post,w,done,read,root,hc,hi,hr,hp,hm,hz⟩ := rc.2 i
    have safe := hy u (fun h => out (.inr (.inr h))) le bound a obs _ _ _ (extend pref root) done w read
    have no := safe old held (values profile s tr v) tr.beta (mask pe old (ve profile s tr v)) ext
    rw [testZ,hc,hi,hr,hp,hm,beforeZ hz] at no
    exact no
  · intro i
    obtain ⟨pre,post,w,done,read,root,hc,hi,hr⟩ := rc.1 i
    have safe := hx u (fun h => out (.inr (.inl h))) le bound a obs _ _ _ (extend pref root) done w read
    have no := safe old held (values profile s tr v) tr.beta (mask pe old (ve profile s tr v)) ext
    rw [testR,hc,hi,beforeR hr] at no
    exact no

theorem sound (hq : q ≤ 2^128)
    (threshold : ∀ x, WhirEtaCounting.initial.A ≤ (cfg x).cert.A) (guarded : Fresh prep profile) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n ∧ ∀ u ∉ exc, (path prep u).length ≤ q →
      let x := answer prep u
      ∀ a, Observed profile a u step start q →
      let s := stage ctx (env x) a
      let d := (env x).layout a
      ∀ (tr : Trace profile u (history step q start u).2 s.L s.B s.C) (v : View r),
        let pe := tr.c ++ tr.gap''
        let old := oldAt step start q profile etaTag pe u
        let p := packet (commits ctx a) old (values profile s tr v) tr.beta (mask pe old (ve profile s tr v))
        let c := d.circuit tr.p (earlyView profile s v)
        ∀ (t : Round k) (msgs : Fin k → Msg) (claims : ℕ → K),
        (child profile a u).input <+: tr.p → Ready profile pe s.plan u v →
        s.last (tr.a ++ tr.gap) tr.z (midView profile s v) = terminal c t →
        t.rho ≠ 0 → Recurrence t msgs claims →
        Ordered profile s d u (history step q start u).2 pe t msgs →
        WhirCacheAgreement.All (commits ctx a) old (WhirMerkleCache.cache step start q u) ∧
        ∀ state : State K, state.size = 2^15 →
          state.weight = p.weight → state.sigma = WhirAuxLinear.combine p.claims tr.eta →
          WhirOodBinding.Holds ((cfg x).src (mixed p.base p.mask p.ctx tr.eta)) state →
          ∃ ext : Extraction (p.frame (cfg x)),
            (cross ext p.weights p.sent).actual = p.sent ∧
            ((terminal c t).bind (ext.base 0) (ext.base 3)).Consistent ∧
            (∀ i, (c.equations i).value (ext.base 0) (ext.base 3) = 0) ∧
            Correct c (ext.base 0) (ext.base 3) := by
  obtain ⟨e,se,he⟩ := soundWindow prep profile ctx env step start q mask cfg q threshold guarded
  exact ⟨e,(se.trans (WhirHonestWindowBridge.directBudget_le q q n hq)).trans
    (WhirHonestWindowBridge.leBudget q n),fun w out => he w out (.inl rfl)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveGates

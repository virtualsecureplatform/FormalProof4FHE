module
public import FormalProof4FHE.HasteBoots.WhirForkBridge

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirForkGates
open WhirGoldFour (K)
open WhirAuxFork (Parent child Observed)
open WhirForkCache (Bound commits fallback)
open WhirForkBridge (charge)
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

structure Env (r n m k : ℕ) where
  L : ℕ
  B : ℕ
  C : ℕ
  plan : Fin r → Request
  layout : Parent → Layout r n m k
  last : Parent → Input → K → View r → End
  other : Parent → Input → View r → Other

variable {r n m k g : ℕ} (profile ctx : Digest) (env : Env r n m k)

def stage (a : Parent) : Schedule r n :=
  ⟨env.L,env.B,env.C,env.plan,fun _ => commits ctx a,
    fun pre v => book ((env.layout a).circuit pre v),env.last a,env.other a⟩

theorem extend {x y z : Input} {l : ℕ} (pref : x <+: y) (eq : z.take l = y) : x <+: z :=
  pref.trans (eq ▸ List.take_prefix l z : y <+: z)

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (mask : Input → Cache → View (r+3) → Mask)

theorem ledger (aux : Auxiliary S R q g)
    (slots : Fin 8 → WhirAuthenticatedChain.Slot S R) (hq : q ≤ 2^128)
    (threshold : WhirEtaCounting.initial.A ≤ aux.first.cert.A) :
    ∃ exc : Set World, law exc ≤ WhirLedgerTransfer.budget q n ∧ ∀ u ∉ exc,
      WhirAuthenticatedChain.All step start q slots u ∧ Bound profile ctx step start q u ∧
      ∀ a, Observed profile a u step start q →
      let s := stage ctx env a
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
          WhirForkBridge.Certified step start q aux u ⟨aux.first.src (mixed p.base p.mask p.ctx t.eta),state⟩ →
          ∃ ext : Extraction (p.frame aux.first.toConfig),
            (cross ext p.weights p.sent).actual = p.sent ∧
            (e.bind (ext.base 0) (ext.base 3)).Consistent ∧
            ∀ i, (b.equations i).value (ext.base 0) (ext.base 3) = 0 := by

  let st := stage ctx env
  obtain ⟨e,se,he⟩ := WhirForkBridge.sound step start q profile ctx
    (WhirStageReplay.second (st fallback)) (WhirStageReplay.third (st fallback))
    (fun a => WhirStageReplay.data profile (st a)) (fun a => WhirStageReplay.restore profile (st a))
    mask aux slots hq threshold
  obtain ⟨l,sl,hl⟩ := charge step start q profile ctx aux.first.toConfig linTag env.plan
    (fun a => early (st a)) n (fun a => early_count (st a))
  obtain ⟨f,sf,hf⟩ := charge step start q profile ctx aux.first.toConfig foldTag
    (WhirStageReplay.first (st fallback)) (fun a => later profile (st a)) 5 (fun a => later_count profile (st a))
  refine ⟨e ∪ (l ∪ f),(measure_union_le _ _).trans (add_le_add se
    ((measure_union_le _ _).trans (add_le_add sl sf))),?_⟩
  intro u out
  obtain ⟨auth,bound,bridge⟩ := he u (fun h => out (.inl h))
  refine ⟨auth,bound,?_⟩
  intro a obs s t v pe old p b e pref ready valid nz
  have h := WhirStageReplay.replay profile s t v ready
  have opened := bridge a obs _ _ _ _ _ _ (extend pref h.prior) (extend pref h.full)
    t.stage t.batch _ _ h.beta h.eta (h.fromEta.trans (by rw [h.fromBeta]))
  change WhirCacheAgreement.All (commits ctx a) old _ ∧ _ at opened
  have fromBeta : WhirStageReplay.data profile (st a) (t.b ++ t.gap') (WhirStageReplay.vb profile s t v) =
      values profile s t v := h.fromBeta
  rw [fromBeta] at opened
  obtain ⟨held,accept⟩ := opened
  refine ⟨held,?_⟩
  intro state sz wt sigma path
  obtain ⟨ext,eq⟩ := accept state sz wt sigma path
  have linOk := hl u (fun h => out (.inr (.inl h))) bound a obs _ _ _ pref t.lin _ h.lin old held
    (values profile s t v) t.beta (mask pe old (ve profile s t v)) ext
  have foldProof := hf u (fun h => out (.inr (.inr h))) bound a obs _ _ _ (extend pref h.mid) t.fold _ h.fold
  dsimp only [later,Fin.tail_cons,Fin.cons_zero] at foldProof
  have mid : (t.a ++ t.gap).take (st a).L = t.p := h.mid
  rw [mid] at foldProof
  have foldOk := foldProof old held (values profile s t v) t.beta (mask pe old (ve profile s t v)) ext
  refine ⟨ext,eq,?_⟩
  exact WhirLedgerCandidates.consistent b e (s.other (t.b ++ t.gap') (back profile s.plan s.C v)) t.z t.g
    ext.base valid nz eq linOk foldOk


open WhirGateTransfer (Reader)
open WhirGateLayout (Circuit)
open WhirGateReplay (read same)
section
variable (rd : Reader n m k r)
def Receipts (u : World) (log : List Observation) (L : ℕ) (initial : Input)
    (c : Circuit n m k) (t : Round k) (p : Fin k → Msg) :=
  (∀ i, ∃ pre post v,
    WhirGamma.completed profile rTag pre post (t.r i) (shared u) log ∧
    Ready profile pre rd.plan u v ∧ pre.take L = initial ∧
    (rd.read pre v).circuit = c ∧ (rd.read pre v).index = i ∧ Matches i (rd.read pre v).rs t.r) ∧
  (∀ i, ∃ pre post v,
    WhirGamma.completed profile zTag pre post (t.z i) (shared u) log ∧
    Ready profile pre rd.plan u v ∧ pre.take L = initial ∧
    (rd.read pre v).circuit = c ∧ (rd.read pre v).index = i ∧ (rd.read pre v).rs = t.r ∧
    (rd.read pre v).rho = t.rho ∧ (rd.read pre v).msg = p i ∧ Matches i (rd.read pre v).zs t.z)

variable (s : Schedule r n) (d : Layout r n m k)
    {u : World} {log : List Observation} {whole : Input} {v : View r}
theorem replay {t : Round k} {p : Fin k → Msg}
    (ready : Ready profile whole s.plan u v) (run : Ordered profile s d u log whole t p) :
    Receipts profile (read profile s d) u log s.L (whole.take s.L)
      (d.circuit (whole.take s.L) (back profile s.plan s.L v)) t p := by
  have small (j : Fin r) : (s.plan j).pos ≤ stop profile (s.plan j) := Nat.le_add_right _ _
  have late (i j : Fin k) : stop profile (s.plan (d.rs j)) ≤ (s.plan (d.zs i)).pos :=
    (run.rEnd j).trans ((small _).trans (run.zStart i))
  constructor
  · intro i
    obtain ⟨_,le,post,done⟩ := run.rx i
    have len := (small _).trans le
    refine ⟨_,post,_,done,truncate profile ready _ len,?_⟩
    simp only [WhirGateReplay.read,List.take_take,min_eq_left (run.first i),List.length_take,min_eq_left len,
      back_back profile s v (run.first i),run.rIndex i,true_and]
    intro j hj
    change back profile s.plan (s.plan (d.rs i)).pos v (d.rs j) = t.r j
    rw [back,ite_eq_left (run.rOrder i j hj)]
    exact same profile s ready (run.rx j)
  · intro i
    obtain ⟨_,le,post,done⟩ := run.zx i
    have len := (small _).trans le
    have first := (run.first i).trans ((small _).trans (late i i))
    refine ⟨_,post,_,done,truncate profile ready _ len,?_⟩
    simp only [WhirGateReplay.read,List.take_take,min_eq_left first,List.length_take,min_eq_left len,
      back_back profile s v first,run.zIndex i,run.message i,true_and]
    refine ⟨?_,?_,?_⟩
    · funext j
      rw [back,ite_eq_left (late i j)]
      exact same profile s ready (run.rx j)
    · rw [back,ite_eq_left (run.zStart i)]
      exact same profile s ready run.scale
    · intro j hj
      change back profile s.plan (s.plan (d.zs i)).pos v (d.zs j) = t.z j
      rw [back,ite_eq_left (run.zOrder i j hj)]
      exact same profile s ready (run.zx j)

end

theorem sound (aux : Auxiliary S R q g)
    (slots : Fin 8 → WhirAuthenticatedChain.Slot S R) (hq : q ≤ 2^128)
    (threshold : WhirEtaCounting.initial.A ≤ aux.first.cert.A) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n ∧ ∀ u ∉ exc,
      WhirAuthenticatedChain.All step start q slots u ∧
      ∀ a, Observed profile a u step start q →
      let s := stage ctx env a
      let d := env.layout a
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
          WhirForkBridge.Certified step start q aux u ⟨aux.first.src (mixed p.base p.mask p.ctx tr.eta),state⟩ →
          ∃ ext : Extraction (p.frame aux.first.toConfig),
            (cross ext p.weights p.sent).actual = p.sent ∧
            ((terminal c t).bind (ext.base 0) (ext.base 3)).Consistent ∧
            (∀ i, (c.equations i).value (ext.base 0) (ext.base 3) = 0) ∧
            Correct c (ext.base 0) (ext.base 3) := by

  let rd := fun a => WhirGateReplay.read profile (stage ctx env a) (env.layout a)
  obtain ⟨e,se,he⟩ := ledger profile ctx env step start q mask aux slots hq threshold
  obtain ⟨x,sx,hx⟩ := charge step start q profile ctx aux.first.toConfig rTag env.plan
    (fun a pre v => testR ((rd a).read pre v)) 1 (fun _ _ _ b y => countR _ _ _ b y)
  obtain ⟨y,sy,hy⟩ := charge step start q profile ctx aux.first.toConfig zTag env.plan
    (fun a pre v => testZ ((rd a).read pre v)) 3 (fun _ _ _ b y => countZ _ _ _ b y _ _ _)
  refine ⟨e ∪ (x ∪ y),(measure_union_le _ _).trans (add_le_add se
    ((measure_union_le _ _).trans (add_le_add sx sy))),?_⟩
  intro u out
  obtain ⟨auth,bound,h⟩ := he u (fun h => out (.inl h))
  refine ⟨auth,?_⟩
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
    have safe := hy u (fun h => out (.inr (.inr h))) bound a obs _ _ _ (extend pref root) done w read
    have no := safe old held (values profile s tr v) tr.beta (mask pe old (ve profile s tr v)) ext
    rw [testZ,hc,hi,hr,hp,hm,beforeZ hz] at no
    exact no
  · intro i
    obtain ⟨pre,post,w,done,read,root,hc,hi,hr⟩ := rc.1 i
    have safe := hx u (fun h => out (.inr (.inl h))) bound a obs _ _ _ (extend pref root) done w read
    have no := safe old held (values profile s tr v) tr.beta (mask pe old (ve profile s tr v)) ext
    rw [testR,hc,hi,beforeR hr] at no
    exact no

end
end FormalProof4FHE.HasteBoots.WhirForkGates

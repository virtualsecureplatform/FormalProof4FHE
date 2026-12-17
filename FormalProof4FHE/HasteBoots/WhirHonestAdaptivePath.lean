module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveGates
public import FormalProof4FHE.HasteBoots.WhirForkPath

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptivePath
open WhirForkPath (Public planFor context family)
open WhirGroundQueries (answer)
open WhirHonestScalarScope (Fresh)
open WhirGoldFour (K)
open WhirGateLoop WhirGateLayout WhirGatePlan
open WhirGateCubic (Correct)
open WhirPriorScalars (Ready View back)
open WhirSharedMachine (history shared)
open WhirStageReplay (Trace earlyView midView ve)
open WhirSharedSumcheck (State etaTag)
open WhirCacheAgreement (oldAt)
open WhirOodBinding (Auxiliary Chain)
open WhirBatchBridge (Mask packet)
open WhirEtaBase (Extraction cross)
open WhirMultiProof (Cache mixed Quartic)
open WhirAuxFork (Parent child Observed)
open WhirForkCache (commits fallback)
open WhirAuxWire (Context Path Proof data firstInput)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory
noncomputable section

variable {X : Type} (prep : OracleProgram.Program X) {n m k : ℕ} [NeZero k]
    (pr ctx : Digest) (choose : X → Public n m k)
    {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    {g : ℕ} (mask : Input → Cache → View (count 0 k+3) → Mask)
    (cfg : X → WhirOodBinding.Config 15 2 13 106 g)

theorem gatesWindow (cap : ℕ)
    (threshold : ∀ x, WhirEtaCounting.initial.A ≤ (cfg x).cert.A) (guarded : Fresh prep pr) :
    ∃ exc : Set World, law exc ≤ WhirHonestWindowBridge.directBudget q cap n ∧ ∀ w ∉ exc,
      WhirHonestWindowScalar.Fits prep q cap step start w →
      (WhirLifetimeSearch.path prep w).length ≤ q →
      let x := answer prep w
      let pub := {choose x with ctx := ctx}
      ∀ a, Observed pr a w step start q →
      let s := planFor pr pub a
      ∀ (tr : Trace pr w (history step q start w).2 s.L (lengthB pr s) s.C) (v : View 0) (data : Batch k),
        let pe := tr.c ++ tr.gap''
        let old := oldAt step start q pr etaTag pe w
        let p := packet (s.roots tr.p) old (WhirStageReplay.values pr (stage pr s) tr (view data v))
          tr.beta (mask pe old (ve pr (stage pr s) tr (view data v)))
        let c := s.circuit tr.p (back pr s.old s.L v)
        (child pr a w).input <+: tr.p → Checks data →
        Run data pr w (history step q start w).2 tr.a (tr.a ++ tr.gap) →
        WhirCacheAgreement.All (s.roots tr.p) old (WhirMerkleCache.cache step start q w) ∧
        ∀ state : State K, state.size = 2^15 →
          state.weight = p.weight → state.sigma = WhirAuxLinear.combine p.claims tr.eta →
          WhirOodBinding.Holds ((cfg x).src (mixed p.base p.mask p.ctx tr.eta)) state →
          ∃ ext : Extraction (p.frame (cfg x)),
            (cross ext p.weights p.sent).actual = p.sent ∧
            ((terminal c (result data)).bind (ext.base 0) (ext.base 3)).Consistent ∧
            (∀ i, (c.equations i).value (ext.base 0) (ext.base 3) = 0) ∧
            Correct c (ext.base 0) (ext.base 3) := by

  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveGates.soundWindow prep pr ctx
    (fun x => family pr {choose x with ctx := ctx}) step start q mask cfg cap threshold guarded
  refine ⟨e,se,?_⟩
  intro w out fit le x pub
  have h := he w out fit le
  intro a obs s tr v data pe old p c pref checks path
  have prev : Ready pr pe s.old w v := fun j => Fin.elim0 j
  have size := (WhirGateLoop.receipt tr.lin).1
  rw [tr.lp] at size
  have bound := rounds c.capacity
  have top : tr.a ++ tr.gap <+: pe :=
    (WhirGateLoop.receipt tr.fold).2.trans ((List.prefix_append _ tr.gap').trans
      ((WhirGateLoop.receipt tr.stage).2.trans (List.prefix_append _ tr.gap'')))
  have big := ready pr data path size bound top prev
  have lb : s.L ≤ lengthB pr s := by
    have mid := tr.lm
    rw [List.length_append] at mid
    omega
  have bc : lengthB pr s ≤ s.C := by
    have le := (WhirGateLoop.receipt tr.fold).2.length_le
    have mid := tr.lm
    have endLen := tr.lb
    rw [List.length_append] at endLen
    omega
  have sameC : (layout pr s).circuit tr.p (earlyView pr (stage pr s) (view data v)) = c :=
    congrArg (s.circuit tr.p) (original pr data s v lb bc)
  have stageEq := WhirStageReplay.replay pr (stage pr s) tr (view data v) big
  have term : (stage pr s).last (tr.a ++ tr.gap) tr.z (midView pr (stage pr s) (view data v)) =
      terminal c (result data) := by
    change terminal ((layout pr s).circuit ((tr.a ++ tr.gap).take s.L)
      (earlyView pr (stage pr s) (view data v)))
      (result (parse pr s (tr.a ++ tr.gap) (midView pr (stage pr s) (view data v)))) = _
    have mid : (tr.a ++ tr.gap).take s.L = tr.p := stageEq.mid
    rw [mid,sameC,restored pr data path s size bound bc v]
  have ok := h a obs tr (view data v) (result data) (poly data) (claim data) pref big
  exact ok term checks.1 (recurrence data checks) (ordered pr data path s size bound top)

theorem gates (hq : q ≤ 2^128)
    (threshold : ∀ x, WhirEtaCounting.initial.A ≤ (cfg x).cert.A) (guarded : Fresh prep pr) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n ∧ ∀ w ∉ exc,
      (WhirLifetimeSearch.path prep w).length ≤ q →
      let x := answer prep w
      let pub := {choose x with ctx := ctx}
      ∀ a, Observed pr a w step start q →
      let s := planFor pr pub a
      ∀ (tr : Trace pr w (history step q start w).2 s.L (lengthB pr s) s.C) (v : View 0) (data : Batch k),
        let pe := tr.c ++ tr.gap''
        let old := oldAt step start q pr etaTag pe w
        let p := packet (s.roots tr.p) old (WhirStageReplay.values pr (stage pr s) tr (view data v))
          tr.beta (mask pe old (ve pr (stage pr s) tr (view data v)))
        let c := s.circuit tr.p (back pr s.old s.L v)
        (child pr a w).input <+: tr.p → Checks data →
        Run data pr w (history step q start w).2 tr.a (tr.a ++ tr.gap) →
        WhirCacheAgreement.All (s.roots tr.p) old (WhirMerkleCache.cache step start q w) ∧
        ∀ state : State K, state.size = 2^15 →
          state.weight = p.weight → state.sigma = WhirAuxLinear.combine p.claims tr.eta →
          WhirOodBinding.Holds ((cfg x).src (mixed p.base p.mask p.ctx tr.eta)) state →
          ∃ ext : Extraction (p.frame (cfg x)),
            (cross ext p.weights p.sent).actual = p.sent ∧
            ((terminal c (result data)).bind (ext.base 0) (ext.base 3)).Consistent ∧
            (∀ i, (c.equations i).value (ext.base 0) (ext.base 3) = 0) ∧
            Correct c (ext.base 0) (ext.base 3) := by
  obtain ⟨e,se,he⟩ := gatesWindow prep pr ctx choose step start q mask cfg q threshold guarded
  exact ⟨e,(se.trans (WhirHonestWindowBridge.directBudget_le q q n hq)).trans
    (WhirHonestWindowBridge.leBudget q n),fun w out => he w out (.inl rfl)⟩

theorem wireWindow (cap : ℕ)
    (threshold : ∀ x, WhirEtaCounting.initial.A ≤ (cfg x).cert.A) (guarded : Fresh prep pr) :
    ∃ exc : Set World, law exc ≤ WhirHonestWindowBridge.directBudget q cap n ∧ ∀ u ∉ exc,
      WhirHonestWindowScalar.Fits prep q cap step start u →
      (WhirLifetimeSearch.path prep u).length ≤ q →
      let x := answer prep u
      let pub := {choose x with ctx := ctx}
      ∀ a, Observed pr a u step start q →
      let s := context pr pub a
      ∀ (proof : Proof k) (path : Path pr s u (history step q start u).2 proof) (priorView : View 0),
        let pe := path.c ++ path.later
        let old := oldAt step start q pr etaTag pe u
        let full := Fin.cons path.beta (Fin.cons path.fold (Fin.cons path.lin (view proof.batch priorView)))
        let pack := packet (s.roots (firstInput pr s proof path)) old (data pr s proof path priorView)
          path.beta (mask pe old full)
        let c := WhirAuxWire.instanceAt pr s proof path priorView
        path.child = (child pr a u).input → Checks proof.batch →
        WhirCacheAgreement.All (s.roots (firstInput pr s proof path)) old (WhirMerkleCache.cache step start q u) ∧
        ∀ state : State K, state.size = 2^15 →
          state.weight = pack.weight → state.sigma = WhirAuxLinear.combine pack.claims path.eta →
          WhirOodBinding.Holds ((cfg x).src (mixed pack.base pack.mask pack.ctx path.eta)) state →
          ∃ ext : Extraction (pack.frame (cfg x)),
            (cross ext pack.weights pack.sent).actual = pack.sent ∧
            ((terminal c (result proof.batch)).bind (ext.base 0) (ext.base 3)).Consistent ∧
            (∀ i, (c.equations i).value (ext.base 0) (ext.base 3) = 0) ∧
            Correct c (ext.base 0) (ext.base 3) := by

  obtain ⟨e,se,he⟩ := gatesWindow prep pr ctx choose step start q mask cfg cap threshold guarded
  refine ⟨e,se,?_⟩
  intro u out fit le x pub
  have h := he u out fit le
  intro a obs s proof path v pe old full pack c link ok
  have pref : (child pr a u).input <+: firstInput pr s proof path := by
    rw [← link]
    exact List.prefix_append _ _
  have applied := h a obs (WhirAuxWire.trace pr s proof path) v proof.batch pref ok path.gates
  have eq := WhirAuxWire.data_eq pr s proof path v
  change WhirStageReplay.values pr (stage pr (planFor pr pub a)) _ _ = _ at eq
  rw [eq] at applied
  exact applied

theorem wire (hq : q ≤ 2^128)
    (threshold : ∀ x, WhirEtaCounting.initial.A ≤ (cfg x).cert.A) (guarded : Fresh prep pr) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n ∧ ∀ u ∉ exc,
      (WhirLifetimeSearch.path prep u).length ≤ q →
      let x := answer prep u
      let pub := {choose x with ctx := ctx}
      ∀ a, Observed pr a u step start q →
      let s := context pr pub a
      ∀ (proof : Proof k) (path : Path pr s u (history step q start u).2 proof) (priorView : View 0),
        let pe := path.c ++ path.later
        let old := oldAt step start q pr etaTag pe u
        let full := Fin.cons path.beta (Fin.cons path.fold (Fin.cons path.lin (view proof.batch priorView)))
        let pack := packet (s.roots (firstInput pr s proof path)) old (data pr s proof path priorView)
          path.beta (mask pe old full)
        let c := WhirAuxWire.instanceAt pr s proof path priorView
        path.child = (child pr a u).input → Checks proof.batch →
        WhirCacheAgreement.All (s.roots (firstInput pr s proof path)) old (WhirMerkleCache.cache step start q u) ∧
        ∀ state : State K, state.size = 2^15 →
          state.weight = pack.weight → state.sigma = WhirAuxLinear.combine pack.claims path.eta →
          WhirOodBinding.Holds ((cfg x).src (mixed pack.base pack.mask pack.ctx path.eta)) state →
          ∃ ext : Extraction (pack.frame (cfg x)),
            (cross ext pack.weights pack.sent).actual = pack.sent ∧
            ((terminal c (result proof.batch)).bind (ext.base 0) (ext.base 3)).Consistent ∧
            (∀ i, (c.equations i).value (ext.base 0) (ext.base 3) = 0) ∧
            Correct c (ext.base 0) (ext.base 3) := by
  obtain ⟨e,se,he⟩ := wireWindow prep pr ctx choose step start q mask cfg q threshold guarded
  exact ⟨e,(se.trans (WhirHonestWindowBridge.directBudget_le q q n hq)).trans
    (WhirHonestWindowBridge.leBudget q n),fun w out => he w out (.inl rfl)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptivePath

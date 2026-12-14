module
public import FormalProof4FHE.HasteBoots.WhirForkGates

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirForkPath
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

/-- The verifier reconstructs these values from the bound parent record. -/
structure Public (n m k : ℕ) where
  ctx : Digest
  circuit : Parent → Circuit n m k
  br : Parent → ℕ → K
  ks : Parent → ℕ → K

variable {n m k : ℕ} (pr : Digest) (pub : Public n m k)

def size := (child pr fallback (fun _ => 0)).input.length

theorem child_size (a : Parent) (u : World) : (child pr a u).input.length = size pr := by
  unfold size child
  simp only [TypedTranscriptChild.identityExecute,beginField,finishField,NativeTranscript.receipt,NativeTranscript.query,
    ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,WriterT.run_mk,
    NativeExtensionRequest.prepare,appendBytes,absorb,List.length_append,
    TranscriptFrame.encode_length,bytes,List.length_ofFn,NativeChildSeedView.forkChild_input,
    NativeChildSeedView.seededFrames,TranscriptFrame.encodeMany]

def context (a : Parent) : Context 0 n m k :=
  ⟨size pr,Fin.elim0,fun _ => commits pub.ctx a,fun _ _ => pub.circuit a,
    fun _ _ => pub.br a,fun _ _ => pub.ks a⟩

variable [NeZero k]
def planFor (a : Parent) := WhirAuxWire.setup pr (context pr pub a)
def family : WhirForkGates.Env (count 0 k) n m k :=
  let s := planFor pr pub fallback
  ⟨s.L,lengthB pr s,s.C,(stage pr s).plan,fun a => layout pr (planFor pr pub a),
    fun a => (stage pr (planFor pr pub a)).last,fun a => (planFor pr pub a).other⟩

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    {g : ℕ} (mask : Input → Cache → View (count 0 k+3) → Mask)

theorem gates (aux : Auxiliary S R q g)
    (slots : Fin 8 → WhirAuthenticatedChain.Slot S R) (hq : q ≤ 2^128)
    (threshold : WhirEtaCounting.initial.A ≤ aux.first.cert.A) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n ∧ ∀ w ∉ exc,
      WhirAuthenticatedChain.All step start q slots w ∧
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
          WhirForkBridge.Certified step start q aux w ⟨aux.first.src (mixed p.base p.mask p.ctx tr.eta),state⟩ →
          ∃ ext : Extraction (p.frame aux.first.toConfig),
            (cross ext p.weights p.sent).actual = p.sent ∧
            ((terminal c (result data)).bind (ext.base 0) (ext.base 3)).Consistent ∧
            (∀ i, (c.equations i).value (ext.base 0) (ext.base 3) = 0) ∧
            Correct c (ext.base 0) (ext.base 3) := by

  obtain ⟨e,se,he⟩ := WhirForkGates.sound pr pub.ctx (family pr pub) step start q mask aux slots hq threshold
  refine ⟨e,se,?_⟩
  intro w out
  obtain ⟨auth,h⟩ := he w out
  refine ⟨auth,?_⟩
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

theorem wire (aux : Auxiliary S R q g)
    (slots : Fin 8 → WhirAuthenticatedChain.Slot S R) (hq : q ≤ 2^128)
    (threshold : WhirEtaCounting.initial.A ≤ aux.first.cert.A) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n ∧ ∀ u ∉ exc,
      WhirAuthenticatedChain.All step start q slots u ∧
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
          WhirForkBridge.Certified step start q aux u ⟨aux.first.src (mixed pack.base pack.mask pack.ctx path.eta),state⟩ →
          ∃ ext : Extraction (pack.frame aux.first.toConfig),
            (cross ext pack.weights pack.sent).actual = pack.sent ∧
            ((terminal c (result proof.batch)).bind (ext.base 0) (ext.base 3)).Consistent ∧
            (∀ i, (c.equations i).value (ext.base 0) (ext.base 3) = 0) ∧
            Correct c (ext.base 0) (ext.base 3) := by

  obtain ⟨e,se,he⟩ := gates pr pub step start q mask aux slots hq threshold
  refine ⟨e,se,?_⟩
  intro u out
  obtain ⟨auth,h⟩ := he u out
  refine ⟨auth,?_⟩
  intro a obs s proof path v pe old full pack c link ok
  have pref : (child pr a u).input <+: firstInput pr s proof path := by
    rw [← link]
    exact List.prefix_append _ _
  have applied := h a obs (WhirAuxWire.trace pr s proof path) v proof.batch pref ok path.gates
  have eq := WhirAuxWire.data_eq pr s proof path v
  change WhirStageReplay.values pr (stage pr (planFor pr pub a)) _ _ = _ at eq
  rw [eq] at applied
  exact applied

open WhirSharedPath (Instance suffix pack initialState)
open WhirClaimWords (Flags combine)
open WhirGroupSlots (Info)
open WhirAuxMask (readRoot readClaim read_root read_claim)

variable (slots : Fin 8 → WhirAuthenticatedChain.Slot S R)

/-- The batching argument can consume the original transcript proof or the
recovered mixed row together with the authenticated group openings. -/
def Evidence (w : World) (aux : Auxiliary S R q g) (i : Instance) (old : Cache)
    (a : WhirBatchBridge.Data) (beta eta : K) :=
  WhirFinalPath.Run step start q slots w aux i old a beta eta ∨
    (WhirOodBinding.Holds (aux.first.src (WhirSharedPath.sourceWord i old eta))
        (initialState i a beta eta) ∧
      ∃ tab blocks js, WhirGroupSlots.Checked i.groups tab i.commitments
        (WhirMerkleCache.cache step start q w) blocks js)

theorem scheduled (cfg : WhirFinalPath.Setup S R q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q ∧
      ∀ world ∉ exc, ∀ parent, Observed pr parent world step start q →
        let s := context pr pub parent
        ∀ (proof : Proof k) (path : Path pr s world (history step q start world).2 proof)
          (groups : Info) (f : Flags) (root : Digest) (maskClaim : Quartic),
        let pe := path.c ++ path.later
        let old := oldAt step start q pr etaTag pe world
        let a := data pr s proof path (fun _ => 0)
        let claims := combine a path.beta f
        let inst : Instance := ⟨commits pub.ctx parent,groups,claims,root,maskClaim⟩
        let c := pub.circuit parent
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack inst old a path.beta
        path.child = (child pr parent world).input →
        path.later = suffix inst → Checks proof.batch →
        Evidence step start q slots world aux inst old a path.beta path.eta →
        (∀ i, WhirMultiProof.metadata inst.commitments.ctx old (inst.commitments.roots i) = groups i) ∧
        ∃ extraction : Extraction (P.frame aux.first.toConfig),
          (cross extraction P.weights P.sent).actual = P.sent ∧
          ((terminal c (result proof.batch)).bind (extraction.base 0) (extraction.base 3)).Consistent ∧
          (∀ i, (c.equations i).value (extraction.base 0) (extraction.base 3) = 0) ∧
          Correct c (extraction.base 0) (extraction.base 3) := by
  obtain ⟨e,se,he⟩ := wire pr pub step start q WhirAuxMask.parse
    (WhirFinalPath.Setup.build q cfg) slots hq (le_refl _)
  obtain ⟨b,sb,hb⟩ := WhirAuxMask.protect step start q pr
  refine ⟨e ∪ b,(measure_union_le _ _).trans (add_le_add se sb),?_⟩
  intro w out parent obs s proof path groups f root x pe old a claims inst c aux P link framed checks run
  obtain ⟨auth,h⟩ := he w (fun z => out (.inl z))
  have eq : path.c ++ path.later = (path.c ++ WhirSharedPath.bytes inst) ++ WhirAuxMask.frame root x := by
    rw [framed,suffix,List.append_assoc]
  have opens := hb w (fun z => out (.inr z)) _ _ _ path.fourth
  have rootEq : readRoot (path.c ++ path.later) = root := by rw [eq,read_root]
  have claimEq : readClaim (path.c ++ path.later) = WhirMultiProof.extValue x := by rw [eq,read_claim]
  rw [rootEq] at opens
  have applied := h parent obs proof path (fun _ => 0) link checks
  dsimp only [WhirAuxMask.parse] at applied
  rw [rootEq,claimEq] at applied
  obtain ⟨held,accepts⟩ := applied
  obtain ⟨wt,sg⟩ := WhirInstanceFrame.initial inst.commitments old a path.beta path.eta
    root x claims (WhirClaimWords.computed a path.beta f)
  have finish := accepts (initialState inst a path.beta path.eta) rfl wt.symm sg.symm
  rcases run with run | ⟨valid,_,_,_,group⟩
  · have tr := WhirFinalPath.replay step start q slots w aux inst old a path.beta path.eta run
    obtain ⟨verified,metadata⟩ := WhirSharedPath.chain step start q slots w aux inst old a path.beta path.eta
      auth held opens tr
    exact ⟨metadata,finish (Or.inl verified)⟩
  · exact ⟨fun j => (WhirGroupSlots.authenticated _ held group j).1,finish (Or.inr valid)⟩

end
end FormalProof4FHE.HasteBoots.WhirForkPath

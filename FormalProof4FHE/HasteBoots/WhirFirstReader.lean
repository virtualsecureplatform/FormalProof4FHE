module
public import FormalProof4FHE.HasteBoots.WhirDigestReads

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirFirstReader
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirGatePlan (count)
open WhirGateLoop (receipt)
open WhirAuxWire (Path Proof)
open WhirPriorScalars (Request View Ready back)
open WhirTotalView (view bad ready prefix_view)
open WhirForkPath (Public context planFor)
open WhirForkCache (fallback)
open WhirForkVerifier (Wire Output Accepted)
open WhirSharedSumcheck (etaTag)
open WhirRowReplay (stride)
open WhirSharedMachine (history shared)
open WhirAuxFork (Parent)
noncomputable section

variable {n m k : ℕ} [NeZero k] (pr : Digest) (pub : Public n m k)


open WhirInitialReplay (schedule prior requests offset)
open WhirMultiProof (Cache Safe Collision mixed extValue)
open WhirSharedPath (Instance sourceWord initialState)
open WhirSharedSumcheck (State)
open WhirForkVerifier (inst stage)
open WhirMerkleCache (cache)
open WhirDigestReads (On Same needed)
open WhirAuxMask (frozenMask readRoot readClaim)
open WhirInstanceFrame (weighted weights)
open WhirProofLoop (Word)

abbrev Reader (k : ℕ) := Input → View (count 0 k+3) → Cache

def state (data : WhirBatchBridge.Data) (beta eta claim : K) : State K :=
  ⟨2^15,0,weights data beta,
    weighted (fun i => weighted (data.sent i) beta) eta + eta^4 * claim⟩

omit [NeZero k] in
theorem state_eq (a : Parent) (wire : Wire k) (data : WhirBatchBridge.Data) (beta eta : K) :
    state data beta eta (extValue wire.mask) =
      initialState (inst pub a wire data beta) data beta eta := by
  simp only [state,initialState,inst,WhirInstanceFrame.sigma,WhirClaimWords.combine,
    WhirClaimWords.decoded]

variable (read : Reader k)

def atEta (key : Input) (v : View (count 0 k+3)) (eta : K) : Word 15 2 × State K :=
  let localCache := read key v
  let a := WhirForkCache.select pr key localCache
  let db := WhirStageReplay.restore pr (schedule pr pub a) key v
  let c := WhirForkCache.commits pub.ctx a
  let mask := frozenMask localCache (readRoot key) (readClaim key)
  (mixed (WhirBatchBridge.base c localCache) mask.proof c.ctx eta,
    state db.1 db.2 eta (readClaim key))

def block : WhirDynamicPlan.Block 15 2 where
  r := count 0 k+4
  prior := requests pr pub
  init := fun xs v =>
    atEta pr pub read (xs.take (offset pr pub))
      (back pr (prior pr pub) (offset pr pub) (Fin.tail v)) (v 0)

def required (pre : Input) (i : Instance) (old : Cache) :=
  insert (WhirAuxFork.read pr pre) (needed i old)

theorem limit (pre : Input) (i : Instance) (old : Cache) :
    (required pr pre i old).card ≤ 5*2^16 :=
  (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right
    (WhirDigestReads.size i old) 1).trans (by decide))

variable {S R : Type} {step : S → OracleMachine.Command S R} {start : S} {q : ℕ}
    {a : Parent} {wire : Wire k} {o : Output k} {u : World}

theorem seed (h : Accepted pr pub a wire step start q u o) :
    cache step start q u (WhirAuxFork.key pr a) = some (WhirAuxFork.read pr o.preEta) := by
  have pref : (WhirAuxFork.child pr a u).input <+: o.preEta := by
    rw [← h.initial,← h.key]
    exact (List.prefix_append _ _).trans ((receipt h.path.first).2.trans
      ((List.prefix_append _ _).trans ((receipt h.path.second).2.trans
        ((List.prefix_append _ _).trans ((receipt h.path.third).2.trans (List.prefix_append _ _))))))
  obtain ⟨rest,eq⟩ := pref
  obtain ⟨tail,head⟩ := WhirAuxFork.child_header pr a u
  rw [← eq,head,List.append_assoc,WhirAuxFork.quoted]
  exact WhirAuxFork.cached pr a u step start q h.forked

theorem select {candidate final : Cache} {key : Input}
    (clean : ¬ Collision final) (hit : final (WhirAuxFork.key pr a) = some (WhirAuxFork.read pr key))
    (same : Same final candidate (WhirAuxFork.read pr key)) :
    WhirForkCache.select pr key candidate = a := by
  have found : ∃ x, candidate x = some (WhirAuxFork.read pr key) :=
    ⟨_,(same _).mp hit⟩
  have eq : found.choose = WhirAuxFork.key pr a :=
    Classical.byContradiction fun ne => clean ⟨_,_,_,ne,(same _).mpr found.choose_spec,hit⟩
  rw [WhirForkCache.select,WhirAuxFork.lookup,WhirSeedOrder.recover,dite_eq_left found,
    eq,WhirAuxFork.decoded,Option.getD_some]

theorem init (h : Accepted pr pub a wire step start q u o) (good : u ∉ bad)
    (len : o.post.length = WhirNonceOffsets.initial pr pub) {old : Cache}
    (clean : ¬ Collision (cache step start q u))
    (held : WhirCacheAgreement.All (WhirForkCache.commits pub.ctx a) old (cache step start q u))
    (mask : Safe old (cache step start q u) wire.root 15)
    (seen : On (cache step start q u) (read o.preEta (view pr o.preEta (prior pr pub) u))
      (required pr o.preEta (inst pub a wire (stage pub a wire o.batch o.lin o.fold) o.beta) old)) :
    let data := stage pub a wire o.batch o.lin o.fold
    let i := inst pub a wire data o.beta
    (block pr pub read).init o.post (view pr o.post (requests pr pub) u) =
      (sourceWord i old o.eta,initialState i data o.beta o.eta) := by
  intro data i
  let candidate := read o.preEta (view pr o.preEta (prior pr pub) u)
  have sel := select pr clean (seed pr pub h) (seen _ (Finset.mem_insert_self ..))
  have fixed := WhirDigestReads.stable (inst := i) held mask
  have agree : On old candidate (needed i old) :=
    fun d hd x => (fixed d hd x).trans (seen d (Finset.mem_insert_of_mem hd) x)
  have root : readRoot o.preEta = wire.root := by
    rw [← h.key,h.framed,WhirSharedPath.suffix,← List.append_assoc,WhirAuxMask.read_root]
    rfl
  have claim : readClaim o.preEta = extValue wire.mask := by
    rw [← h.key,h.framed,WhirSharedPath.suffix,← List.append_assoc,WhirAuxMask.read_claim]
    rfl
  obtain ⟨key,eta,priorEq⟩ := WhirInitialReplay.endView pr pub a h good len
  simp only [block,key,eta,priorEq,atEta,sel,WhirInitialReplay.restored pr pub a h good,
    root,claim,state_eq pub a wire,WhirDigestReads.mixed_eq i o.eta agree]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirFirstReader

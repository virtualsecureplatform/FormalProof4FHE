module
public import FormalProof4FHE.HasteBoots.WhirHonestMainChain

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestMainObserved
open WhirHonestAdaptiveSumcheck (extend)
open WhirHonestMainChain (Connects Ends Chain)
open WhirMainObserved (Round FinalRound Execution)
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirMainInner (Readers schedule)
open WhirMainChecks (third)
open WhirDynamicPlan (Block)
open WhirTotalView (view)
open WhirMultiProof (Cache extWord)
open WhirMainFold (Edge)
open WhirOodBinding (Node)
open WhirMainSegment (program chosen)
open WhirVeilFirst (nextNode)
open WhirProofLoop (execute advance post challenges Stage Output Record)
open WhirMainOpenings (answer Final finish)
open WhirMainStages (opening)
open WhirStageReader (Spec Message)
open WhirSharedMachine (history)
open WhirForkExecution (Passed)
open WhirProofRounds (Opening authenticate)
open WhirMerkleCache (cache)
open WhirMainConfigured (Inputs configured)
open WhirMainInitial (install)
open WhirProofRounds (key)
open WhirMainConfigured (loc0 loc1 loc2 loc3 dst2 dst3)
open WhirMainCache (inputs FirstRound readWord)
open WhirMainCarry (Matches)
open WhirMultiProof (Collision)
open WhirMainHits (Hits selfSafe)
open WhirMainCache (Shape pointAt sameState folded)
open WhirMainReconstruct (Caches build readers)
open WhirNonceLocator (Locator Correct grow)
open WhirMainRouting (select lastSelected)
open WhirOodBinding (Root)
open WhirProofRounds (auth Queries)
open WhirMultiProof (ext_binding)
open WhirVeilFirst (expected)
open WhirOpeningRows (unique)
open WhirJointQueries (positions)
open WhirMainOpenings (attempt)
open WhirRootReader (digest digest_eq)
open WhirTotalView (bad)
noncomputable section

variable {S R : Type} {q b k d n g p r : ℕ}
    (step : S → OracleMachine.Command S R) (start : S) (w : World)
    (ctx : Digest) (fuel : ℕ) (pr : Digest)
    (grind : g = 17 ∨ g = 18) (base : Readers S R q) (spec : Spec p r) (msg : Message spec)

variable {N : ℕ} (c : Edge S R q b k d n g) (round : ℕ) (sample : Cache)
    (z : Locator N) (data : Block b k)
    (dest : Input → WhirPriorScalars.View (WhirDynamicPlan.count N data) → Root d)

theorem middle {src : Node (d+k)} {before post : Input} {root nextRoot : Digest}
    {dst : Node d} {point : Input} (target : Input → Digest → Root d)
    (reader : ∀ xs v, dest xs v = target xs (digest xs))
    (good : w ∉ bad) (timely : w ∉ WhirSeedPrefix.bad step start q 32)
    (safe : ¬ Collision (cache step start q w)) (counts : WhirMainTickets.Counts n)
    (cap : n ≤ 106)
    (head : before.head? = some 0)
    (incoming : src.root = c.src (extWord ctx round sample root b k))
    (shape : Shape (d+k) src.state)
    (long : WhirProbeLength.Long z) (loc : Correct z before)
    (init : data.init before (view c.profile before data.prior w) =
      (extWord ctx round sample root b k,src.state))
    (run : Round step start w ctx fuel (WhirMainRouting.install step c round z data dest)
      round sample src before root dst post nextRoot point) :
    let edge := WhirMainRouting.install step c round z data dest
    Connects step start q edge w src dst ∧ post.head? = some 0 ∧ dst.root = target point nextRoot ∧
    Shape d dst.state ∧ Correct (grow z c.profile round k n) post ∧
    (pointAt c.profile z k round post = point ∧ digest point = nextRoot) ∧
    WhirMainCarry.Matches edge w (grow z c.profile round k n) post dst := by
  obtain ⟨st,out,op,hit,ok,opened,eq,rfl,rfl,rfl⟩ := run
  let edge := WhirMainRouting.install step c round z data dest
  let word := extWord ctx round sample root b k
  let a := chosen edge w round before st out word
  let resp := answer c.w a.alpha op out.reply.queries (b := b)
  have selected := select step start c round z data dest loc init (st := st) (fuel := fuel) ok
  have accepted := WhirMainTickets.valid step start round w fuel edge _ _ _ _ _ good timely counts selected
  have replay := WhirHonestScalarSegment.block step start edge w round fuel src.state before
    st out word head good shape.1 accepted
  obtain ⟨tr,shift,prior,postEq,h⟩ := WhirMainSegment.trace step start edge w round fuel src.state before
    st out word good shape.1
    accepted
  have same : ∀ i : Fin (2^b), i.val ∈ unique a w n → expected edge a i = resp i := by
    intro i hi
    have order := (WhirProofRounds.drawn h.drawOk).2.2.2.1
    rw [h.seed] at order
    have mem : i.val ∈ out.reply.queries.unique := by rw [Queries.unique,order]; exact hi
    unfold expected
    rw [show a.word = extWord ctx round sample root b k from rfl,hit i mem,
      ext_binding (selfSafe _ _ safe) (auth step start q w opened) i mem]
    rfl
  obtain ⟨next,found⟩ := WhirMainCache.locate w fuel z round loc (c := c)
    (s := src.state) (st := st) ok
  have keys := found _ (List.prefix_refl _)
  have front := extend head prior
  refine ⟨?_,?_,?_,?_,next,keys,?_⟩
  · have conn := WhirHonestMainChain.connects step start edge w a front h replay resp same cap
      (WhirProbeLength.round long loc good selected.passed)
    rw [eq]
    change Connects step start q edge w ⟨c.src word,src.state⟩ _ at conn
    rw [← incoming] at conn
    exact conn
  · rw [postEq]
    exact extend (extend front (WhirShiftBytes.queries b n h.drawOk).1) (List.prefix_append _ _)
  · rw [eq]
    exact (reader _ a.view).trans (congrArg (target _) keys.2)
  · rw [eq]
    exact folded st.checks out.trace shape
  · rw [eq]
    exact WhirMainCarry.transfer step start edge w round fuel _ resp good selected next
      (List.prefix_refl _) same

theorem last (a : Inputs) {src : Node 9} {before : Input} {root : Digest}
    (good : w ∉ bad) (timely : w ∉ WhirSeedPrefix.bad step start q 32)
    (safe : ¬ Collision (cache step start q w))
    (head : before.head? = some 0)
    (link : src.root = (schedule pr grind base).last.src (extWord ctx 3 sample root 12 3))
    (shape : Shape 9 src.state)
    (loc : Correct (loc3 pr spec) before)
    (init : a.last.init before (view pr before a.last.prior w) =
      (extWord ctx 3 sample root 12 3,src.state))
    (run : FinalRound step start w ctx fuel pr grind base sample src before root) :
    let cfg := configured step ctx pr grind base spec a
    Ends step start q cfg.pick (schedule pr grind cfg).last w src := by
  obtain ⟨polys,recs,proof,hit,loop,ok⟩ := run
  let cfg := configured step ctx pr grind base spec a
  let edge := (schedule pr grind cfg).last
  let word := extWord ctx 3 sample root 12 3
  let tr : Transcript := ⟨post 3 recs before,pr⟩
  obtain ⟨layout,reader,localOk,pick⟩ := lastSelected step (loc3 pr spec)
    (schedule pr grind base).last a.last (q := q) (s := src.state) (w := w) loc init
  have cover := WhirMainTickets.terminal step start w fuel src.state before edge layout cfg.pick good
    localOk.1 localOk.2.2.2.2.1 loop pick ok timely
  have access := WhirDynamicAccess.inputs 3 w edge reader src.state before word good loop layout localOk
  have replay := WhirHonestScalarSegment.terminal w 3 fuel edge (history step q start w).2
    head shape.1 loop access
  have check := WhirProofLoop.block_ok 3 fuel edge w (history step q start w).2 loop access
  obtain ⟨sums,draws,_⟩ := WhirPublicRounds.block_ok edge w 3 step start word
    (challenges recs) src.state _ shape.1 check
  exact WhirHonestMainChain.finishRound step start w edge cfg.pick src _ tr proof ctx root sample
    (challenges recs) (extend head (WhirAlphaPlan.reads pr 3 fuel loop).1) safe hit link sums replay draws cover ok

variable (maps : Caches)

open WhirMainReconstruct (claim1 claim2 claim3)

private theorem foldPrefix {log : List Observation} {a b : Input} {xs : Fin r → WhirGoldFour.K}
    (h : WhirGamma.chain pr WhirRowSearch.multiLabel (WhirSharedMachine.shared w) log b r a xs) :
    a <+: b := by
  induction r generalizing a with
  | zero =>
    rw [WhirGamma.chain] at h
    rw [h]
  | succ r ih =>
    rw [WhirGamma.chain] at h
    obtain ⟨f,st,mid,run,val,seen,rest⟩ := h
    have draw : WhirGamma.completed pr WhirRowSearch.multiLabel a mid (xs 0)
        (WhirSharedMachine.shared w) log := ⟨f,st,run,val,seen⟩
    exact (WhirGateLoop.receipt draw).2.trans (ih rest)

theorem stage {log : List Observation} {w : World} {fuel : ℕ}
    (head : msg.head.head? = some 0) (seen : WhirStageAudit.Draws pr fuel spec msg w log) :
    msg.out.second.1.head? = some 0 := by
  obtain ⟨a,b,c,d,e⟩ := WhirStageExecution.receipts pr fuel msg.head msg.values msg.cross
    msg.middle msg.suffix seen.1
  have ga := extend (extend head (List.prefix_append _ _)) (WhirGateLoop.receipt a).2
  have be := extend (extend ga (List.prefix_append _ _)) (WhirGateLoop.receipt b).2
  have fold := extend (extend be (List.prefix_append _ _)) (foldPrefix w pr c)
  have first := extend (extend fold (List.prefix_append _ _)) (WhirGateLoop.receipt d).2
  exact extend first (WhirGateLoop.receipt e).2

theorem chain {m : ℕ} (eq : p = m) (payload : Message (WhirStageReader.resize spec eq))
    (head : payload.head.head? = some 0)
    (seen : WhirStageAudit.Draws pr fuel _ payload w (history step q start w).2)
    (good : w ∉ bad) (timely : w ∉ WhirSeedPrefix.bad step start q 32)
    (safe : ¬ Collision (cache step start q w))
    (sound : WhirVeilOffsets.Sound pr spec step start q w)
    (run : Execution step start w ctx fuel pr grind base _ payload maps) :
    let cfg := readers step ctx pr grind base spec maps
    Chain step start q pr grind cfg w
      (WhirMainInner.node pr grind cfg (opening _ payload pr)) := by
  subst m
  let a := build step ctx pr grind base spec maps
  let data := inputs ctx pr spec a
  let cfg := readers step ctx pr grind base spec maps
  obtain ⟨x,y,z,u,v,h,rx,ry,rz,px,py,pz,one,two,three,four⟩ := run
  obtain ⟨hx,lx,sx,locx,keyx⟩ := WhirMainCache.first step start w ctx fuel pr grind base
    spec payload a seen one
  have first := (WhirMainConfigured.beginOk step start w ctx fuel pr grind base spec payload
    (install pr spec data) seen hx).1
  have cx := WhirMainCarry.first step start w fuel ctx pr grind cfg spec payload
    good timely safe sound seen first
  obtain ⟨firstLink,frontX⟩ := (WhirHonestMainChain.beginRound step start w ctx fuel pr grind cfg spec payload
    good timely safe sound seen (stage pr spec payload head seen) first)
  have initX : data.second.init u (view pr u data.second.prior w) =
      (extWord ctx 1 (a.cache1 px) rx 15 4,x.state) :=
    Prod.ext (readWord w ctx pr (loc0 pr spec) 17 a.cache1 a.second keyx)
      (sameState (s := (data.second.init u (view pr u data.second.prior w)).2)
      ⟨rfl,rfl⟩ sx (claim1 step w ctx pr grind base spec maps u x cx))
  obtain ⟨hy,frontY,ly,sy,locy,keyy,cy⟩ := middle step start w ctx fuel (schedule pr grind base).second 1
    (a.cache1 px) (loc1 pr spec) data.second (dst2 ctx pr grind base data)
    (fun xs root => (third pr grind base).src (extWord ctx 2 (a.cache2 xs) root 13 4))
    (fun _ _ => rfl) good timely safe (Or.inl rfl) (by decide) frontX lx sx (WhirProbeLength.second pr spec) locx initX two
  have initY : data.third.init v (view pr v data.third.prior w) =
      (extWord ctx 2 (a.cache2 py) ry 13 4,y.state) :=
    Prod.ext (readWord w ctx pr (loc1 pr spec) 13 a.cache2 a.third keyy)
      (sameState (s := (data.third.init v (view pr v data.third.prior w)).2)
      ⟨rfl,rfl⟩ sy (claim2 step w ctx pr grind base spec maps v y cy))
  obtain ⟨hz,frontZ,lz,sz,locz,keyz,cz⟩ := middle step start w ctx fuel (third pr grind base) 2
    (a.cache2 py) (loc2 pr spec) data.third (dst3 ctx pr grind base data)
    (fun xs root => (schedule pr grind base).last.src (extWord ctx 3 (a.cache3 xs) root 12 3))
    (fun _ _ => rfl) good timely safe (Or.inr (Or.inl rfl)) (by decide) frontY ly sy (WhirProbeLength.third pr spec) locy initY three
  have initZ : data.last.init h (view pr h data.last.prior w) =
      (extWord ctx 3 (a.cache3 pz) rz 12 3,z.state) :=
    Prod.ext (readWord w ctx pr (loc2 pr spec) 9 a.cache3 a.last keyz)
      (sameState (s := (data.last.init h (view pr h data.last.prior w)).2)
      ⟨rfl,rfl⟩ sz (claim3 step w ctx pr grind base spec maps h z cz))
  exact ⟨x,y,z,firstLink,hy,hz,
    last step start w ctx fuel pr grind base spec (a.cache3 pz) (install pr spec data)
      good timely safe frontZ lz sz locz initZ four⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestMainObserved

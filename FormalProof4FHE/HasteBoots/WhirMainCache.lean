module
public import FormalProof4FHE.HasteBoots.WhirMainInitial

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainCache
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirMainInner (Readers schedule corrected initial)
open WhirMainChecks (third batch)
open WhirDynamicPlan (Block)
open WhirTotalView (view)
open WhirMultiProof (Cache extWord Quartic)
open WhirMainFold (Edge)
open WhirOodBinding (Node Root)
open WhirMainSegment (program chosen)
open WhirMainPath (Later First Last Path)
open WhirVeilFirst (nextNode)
open WhirProofLoop (execute advance post challenges Stage Output Record)
open WhirMainOpenings (answer Final finish)
open WhirMainColumns (Columns combined mask)
open WhirLiftCache (Groups words)
open WhirMainStages (opening)
open WhirStageReader (Spec Message read pre)
open WhirSharedMachine (history)
open WhirAuthenticatedChain (Slot snapshot)
open WhirForkExecution (Passed)
open WhirProofRounds (Opening authenticate)
open WhirFoldTransfer (layout)
open WhirMerkleCache (cache)
open WhirVeilWire (Proof response)
open WhirRootReader (digest digest_eq)
open WhirAuthenticatedChain (All)
open WhirMainConfigured (Inputs configured)
open WhirMainInitial (install)
open WhirMultiProof (Safe targets)
open WhirMerkleCache (cut cache_eq prefix_seen)
open WhirDigestReads (On)
open WhirProofLoop (after)
open WhirProofRounds (key)
noncomputable section

variable {S R : Type} {q b k d n g p r : ℕ}
    (step : S → OracleMachine.Command S R) (start : S) (w : World)
    (slots : Fin 6 → Slot S R) (ctx : Digest) (fuel : ℕ) (pr : Digest)
    (grind : g = 17 ∨ g = 18) (base : Readers S R q) (spec : Spec p r) (msg : Message spec)
    (a : Inputs)

/-- A reader may use any intermediate cache. Only the digests in
the snapshot's tree need to be reproduced at that point. -/
def Window (limit : ℕ) (slot : Slot S R) (old sample : Cache) (root : Digest) (depth : ℕ) :=
  ∃ j, cut step start slot.stop limit w ≤ j ∧ j ≤ limit ∧
    On (cache step start j w) sample (targets old root depth)

theorem stable {slot : Slot S R} {old sample : Cache} {root : Digest}
    (mark : snapshot step start q slot w = ⟨ctx,root,old,b⟩)
    (safe : Safe old (cache step start q w) root b)
    (win : Window step start w q slot old sample root b) :
    On old sample (targets old root b) := by
  obtain ⟨j,lo,hi,agree⟩ := win
  have frozen : cache step start (cut step start slot.stop q w) w = old :=
    congrArg WhirAuthenticatedChain.Snapshot.old mark
  intro d hd x
  refine Iff.trans ?_ (agree d hd x)
  constructor
  · intro h
    rw [← frozen,cache_eq] at h
    exact (cache_eq _ _ _ _ _ _).mpr ⟨prefix_seen step start lo w x h.1,h.2⟩
  · intro h
    rw [cache_eq] at h
    by_contra no
    exact safe.stable ⟨x,d,hd,(cache_eq _ _ _ _ _ _).mpr
      ⟨prefix_seen step start hi w x h.1,h.2⟩,no⟩

theorem ofHistory {slot : Slot S R} {old sample : Cache} {root : Digest} {depth j : ℕ}
    (lo : cut step start slot.stop q w ≤ j) (hi : j ≤ q)
    (read : sample = cache step start j w) :
    Window step start w q slot old sample root depth := by
  subst sample
  exact ⟨j,lo,hi,fun _ _ _ => Iff.rfl⟩

/-- A sparse reader can also be justified by digest coverage alone.
Collision freedom forces the preimages in the two caches to coincide. -/
theorem ofSparse {slot : Slot S R} {old sample : Cache} {root : Digest}
    (unique : ¬ WhirMultiProof.Collision (cache step start q w))
    (sound : ∀ x d, sample x = some d → cache step start q w x = some d)
    (cover : ∀ d ∈ targets old root b, d ∈ WhirMerkleCache.prior step start q w →
      ∃ x, sample x = some d) :
    Window step start w q slot old sample root b := by
  refine ⟨q,WhirMerkleCache.cut_le _ _ _ _ _,le_rfl,?_⟩
  intro d hd x
  refine ⟨fun hx => ?_,sound x d⟩
  obtain ⟨y,hy⟩ := cover d hd ((WhirMerkleCache.prior_mem _ _ _ _ _).mpr ⟨x,hx⟩)
  have same : x = y := Classical.byContradiction fun ne =>
    unique ⟨x,y,d,ne,hx,sound y d hy⟩
  exact same.symm ▸ hy

theorem atCut (limit : ℕ) (slot : Slot S R) (old : Cache) (root : Digest) (depth : ℕ)
    (mark : snapshot step start limit slot w = ⟨ctx,root,old,depth⟩) :
    Window step start w limit slot old old root depth :=
  ofHistory step start w le_rfl (WhirMerkleCache.cut_le _ _ _ _ _)
    (congrArg WhirAuthenticatedChain.Snapshot.old mark).symm

open WhirNonceLocator (Locator Correct grow)
open WhirMainConfigured (loc0 loc1 loc2 loc3)
open WhirForkExecution (split returned)
open WhirSharedSumcheck (State)

variable {N : ℕ} (z : Locator N)

/-- The root frame ends immediately before the OOD point challenge. -/
def pointAt (fold round : ℕ) (xs : Input) :=
  xs.take (WhirSchedule.position pr round fold (z.offset (z.locate xs)))

theorem locate {c : Edge S R q b k d n g} {s : State K}
    {before : Input} {st : Stage k} {out : Output k} {log : List Observation}
    (round : ℕ) (loc : Correct z before)
    (run : Passed w log (program c round fuel s before st) out) :
    let pt := key round st.msg (after before out)
    Correct (grow z c.profile round k n) out.reply.post ∧
    ∀ xs : Input, out.reply.post <+: xs →
      pointAt c.profile z k round xs = pt ∧ digest pt = st.msg.nextRoot := by
  obtain ⟨next,sub,_⟩ := WhirMainLocator.advance z round run loc
  refine ⟨next,?_⟩
  obtain ⟨i,len,select⟩ := loc
  obtain ⟨xs,hx,rest⟩ := split run
  obtain ⟨rep,ex,ret⟩ := split rest
  obtain rfl := returned ret
  intro full top
  have pt := (WhirBlockAccess.point_prefix round fuel ex).trans (sub.trans top)
  have pre := (WhirAlphaPlan.reads c.profile round fuel hx).1.trans
    ((List.prefix_append _ _).trans pt)
  refine ⟨?_,digest_eq _ _ _⟩
  rw [pointAt,select full pre,len]
  apply WhirGateLoop.truncate_at pt
  simp only [key,List.length_append,TranscriptFrame.encode_length,List.length_ofFn,
    WhirSchedule.position,WhirSchedule.length c.profile round hx]


def Shape (depth : ℕ) (s : State K) :=
  s.size = 2^depth ∧ s.row = fun _ => 0

def Claims (s t : State K) :=
  s.weight = t.weight ∧ s.sigma = t.sigma

theorem sameState {s t : State K} (a : Shape d s) (b : Shape d t) (eq : Claims s t) :
    s = t := by
  cases s
  cases t
  simp only [Shape,Claims] at *
  simp only [a.1,a.2,b.1,b.2,eq.1,eq.2]

theorem folded {s : State K} (checks : Fin k → WhirPublicRounds.Poly) (xs : Record k)
    (h : Shape (d+k) s) : Shape d (advance k checks xs s) := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rw [advance]
    apply ih
    constructor
    · change s.size / 2 = _
      rw [h.1,Nat.add_succ,pow_succ,Nat.mul_div_cancel _ (by decide)]
    · change WhirSharedSumcheck.fold s.row _ = _
      rw [h.2]
      funext i
      simp [WhirSharedSumcheck.fold]

def withWord (width fold round : ℕ) (reader : Input → Cache) (data : Block b k) : Block b k :=
  { data with init := fun xs v =>
      let pt := pointAt pr z fold round xs
      (extWord ctx (round+1) (reader pt) (digest pt) b k,
        {(data.init xs v).2 with size := 2^width, row := fun _ => 0}) }

/-- Reuse only the weight, sigma and prior requests from each later reader. The
word is reconstructed from the earlier commitment and its cache. -/
def inputs : Inputs :=
  { a with
    second := withWord ctx pr (loc0 pr spec) 17 1 0 a.cache1 a.second
    third := withWord ctx pr (loc1 pr spec) 13 4 1 a.cache2 a.third
    last := withWord ctx pr (loc2 pr spec) 9 4 2 a.cache3 a.last }

theorem readWord {xs pt : Input} {root : Digest} {fold j : ℕ} (width : ℕ)
    (reader : Input → Cache) (data : Block b k)
    (found : pointAt pr z fold j xs = pt ∧ digest pt = root) :
    let block := withWord ctx pr z width fold j reader data
    (block.init xs (view pr xs block.prior w)).1 =
      extWord ctx (j+1) (reader pt) root b k := by
  simp only [withWord,found.1,found.2]

def FirstRound (dst : Node 17) (after : Input) (root : Digest) (point : Input) :=
  let c := (schedule pr grind (configured step ctx pr grind base spec (install pr spec (inputs ctx pr spec a)))).first
  let v := opening spec msg pr
  let word := fun i j => corrected v (layout 19 1 (i,j))
  let before := msg.out.second.1
  let reader := read spec pr (pre spec msg)
  ∃ (st : Stage 1) (out : Output 1) (otp : Quartic) (tail : Fin 228 → Quartic)
    (num : ℕ) (groups : Groups num r) (cols : Columns groups) (tree : Digest)
    (y : Proof out.reply.queries.post.input) (quot : Fin 227 → Quartic) (z : K),
    let key := out.reply.queries.post.input
    let ticket := chosen c w 0 before st out word
    msg.suffix = WhirVeilOffsets.suffix otp tail ∧
    msg.rhs = WhirMultiProof.extValue otp ∧
    Passed w (history step q start w).2 (program c 0 fuel (initial v) before st) out ∧
    reader.word = words groups 19 1 (cache step start q w) ∧
    reader.init.1 = mask (cache step start q w) ctx tree ∧
    Passed w (history step q start w).2
      (batch pr fuel groups cols ctx tree key out.reply.post v.tail y quot) (after,z) ∧
    dst = nextNode c w ticket (advance 1 st.checks out.trace (initial v))
      (response key (combined groups cols key msg.out.fold.xs) y c.w ticket.alpha) out.reply.gamma ∧
    root = st.msg.nextRoot ∧ point = WhirProofRounds.key 0 st.msg (WhirProofLoop.after before out)

theorem first {dst : Node 17} {post : Input} {root : Digest} {point : Input}
    (seen : WhirStageAudit.Draws pr fuel spec msg w (history step q start w).2)
    (run : FirstRound step start w ctx fuel pr grind base spec msg a dst post root point) :
    WhirMainConfigured.Begin step start w ctx fuel pr grind base spec msg (install pr spec (inputs ctx pr spec a))
      dst post root ∧
    dst.root = (schedule pr grind base).second.src (extWord ctx 1 (a.cache1 point) root 15 4) ∧
    Shape 17 dst.state ∧ Correct (loc1 pr spec) post ∧
    pointAt pr (loc0 pr spec) 1 0 post = point ∧ digest point = root := by
  obtain ⟨st,out,otp,tail,num,groups,cols,tree,y,quot,t,bytes,rhs,ok,rows,maskEq,
    checked,eq,rfl,rfl⟩ := run
  have startOk := WhirMainLocator.start pr spec msg seen bytes
  have pass : Passed w (history step q start w).2 (program (schedule pr grind base).first
    0 fuel (initial (opening spec msg pr)) msg.out.second.1 st) out := ok
  have done := (WhirMainChecks.accepted step start w pr fuel groups cols ctx tree
    out.reply.queries.post.input out.reply.post (opening spec msg pr).tail y quot checked).2.1
  have sub := (List.prefix_append out.reply.post _).trans (WhirGateLoop.receipt done).2
  obtain ⟨growOk,early,len⟩ := WhirMainLocator.advance (loc0 pr spec) 0 pass startOk
  refine ⟨⟨st,out,otp,tail,num,groups,cols,tree,y,quot,t,bytes,
    WhirMainInitial.init pr spec msg a seen bytes rhs,ok,rows,maskEq,checked,eq,rfl⟩,?_,?_,
    WhirMainLocator.batch _ pr growOk early len done,
    (locate w fuel (loc0 pr spec) 0 startOk pass).2 post sub⟩
  · rw [eq,← digest_eq 0 st.msg (after msg.out.second.1 out)]
    rfl
  · rw [eq]
    exact folded (d := 17) (s := initial (opening spec msg pr)) st.checks out.trace ⟨rfl,rfl⟩

variable (c : Edge S R q b k d n g) (round : ℕ) (data : Block b k)
    (sample : Cache)

def Round (src : Node (d+k)) (before : Input) (root : Digest)
    (dst : Node d) (after : Input) (nextRoot : Digest) (point : Input) :=
  ∃ (old : Cache) (i : Fin 6) (st : Stage k) (out : Output k) (op : Opening k),
    let word := extWord ctx round old root b k
    let a := chosen c w round before st out word
    snapshot step start q (slots i) w = ⟨ctx,root,old,b⟩ ∧
    Window step start w q (slots i) old sample root b ∧
    Claims (data.init before (view c.profile before data.prior w)).2 src.state ∧
    Passed w (history step q start w).2 (program c round fuel src.state before st) out ∧
    Passed w (history step q start w).2
      (authenticate ctx root round b out.reply.queries.unique op) () ∧
    dst = nextNode c w a (advance k st.checks out.trace src.state)
      (answer c.w a.alpha op out.reply.queries) out.reply.gamma ∧
    after = out.reply.post ∧ nextRoot = st.msg.nextRoot ∧
    point = key round st.msg (WhirProofLoop.after before out)

theorem middle {src : Node (d+k)} {before post : Input} {root nextRoot : Digest}
    {dst : Node d} {point : Input} (target : Input → Digest → Root d)
    (reader : ∀ xs v, c.dst xs v = target xs (digest xs))
    (all : All step start q slots w)
    (incoming : src.root = c.src (extWord ctx round sample root b k))
    (srcShape : Shape (d+k) src.state)
    (canonical : Shape (d+k) (data.init before (view c.profile before data.prior w)).2)
    (loc : Correct z before)
    (word : (data.init before (view c.profile before data.prior w)).1 =
      extWord ctx round sample root b k)
    (run : Round step start w slots ctx fuel c round data sample
      src before root dst post nextRoot point) :
    WhirMainConfigured.Middle step start w slots ctx fuel c round data
      src before root dst post nextRoot ∧ dst.root = target point nextRoot ∧
    Shape d dst.state ∧ Correct (grow z c.profile round k n) post ∧
    pointAt c.profile z k round post = point ∧ digest point = nextRoot := by
  obtain ⟨old,i,st,out,op,mark,win,init,ok,auth,eq,rfl,rfl,rfl⟩ := run
  have safe := WhirMainOpenings.safe step start w slots all mark auth
  have agree := stable step start w ctx mark safe win
  rw [WhirRootReader.word ctx round old sample _ b k agree] at incoming word
  refine ⟨⟨old,i,st,out,op,mark,incoming,Prod.ext word (sameState canonical srcShape init),ok,auth,eq,rfl,rfl⟩,?_,?_,
    (locate w fuel z round loc ok).1,(locate w fuel z round loc ok).2 _ (List.prefix_refl _)⟩
  · rw [eq,nextNode]
    simp only [reader]
    exact congrArg (target _) (digest_eq round st.msg (after before out))
  · rw [eq]
    exact folded st.checks out.trace srcShape

def FinalRound (prefixCache : Cache) (src : Node 9) (before : Input) (root : Digest) :=
  let c := (schedule pr grind base).last
  ∃ (old : Cache) (i : Fin 6) (polys : Fin 3 → WhirPublicRounds.Poly)
    (recs : Record 3) (proof : Final),
    let tr : Transcript := ⟨post 3 recs before,pr⟩
    let e := advance 3 polys recs src.state
    snapshot step start q (slots i) w = ⟨ctx,root,old,12⟩ ∧
    Window step start w q (slots i) old prefixCache root 12 ∧
    Passed w (history step q start w).2 (execute pr 3 fuel 3 polys 0 before src.state.sigma) recs ∧
    Claims (a.last.init before (view pr before a.last.prior w)).2 src.state ∧
    Passed w (history step q start w).2
      (finish tr proof ctx root g c.w (challenges recs) e.weight e.sigma) ()

theorem last {src : Node 9} {before : Input} {root : Digest}
    (all : All step start q slots w)
    (incoming : src.root = (schedule pr grind base).last.src (extWord ctx 3 sample root 12 3))
    (srcShape : Shape 9 src.state)
    (canonical : Shape 9 (a.last.init before (view pr before a.last.prior w)).2)
    (word : (a.last.init before (view pr before a.last.prior w)).1 =
      extWord ctx 3 sample root 12 3)
    (run : FinalRound step start w slots ctx fuel pr grind base a sample src before root) :
    WhirMainConfigured.End step start w slots ctx fuel pr grind base a src before root := by
  obtain ⟨old,i,polys,recs,proof,mark,win,loop,init,ok⟩ := run
  have safe := WhirMainOpenings.final_safe step start w slots all mark ok
  have agree := stable step start w ctx mark safe win
  rw [WhirRootReader.word ctx 3 old sample _ 12 3 agree] at incoming word
  exact ⟨old,i,polys,recs,proof,mark,incoming,loop,Prod.ext word (sameState canonical srcShape init),ok⟩

/-- Evidence for one branch. Each point is fixed by the preceding program.
The later reader premises concern only the weight and sigma. -/
def Execution :=
  let cfg := configured step ctx pr grind base spec (install pr spec (inputs ctx pr spec a))
  ∃ x y z u v h rx ry rz px py pz,
    FirstRound step start w ctx fuel pr grind base spec msg a x u rx px ∧
    Round step start w slots ctx fuel (schedule pr grind cfg).second 1 (inputs ctx pr spec a).second
      (a.cache1 px) x u rx y v ry py ∧
    Round step start w slots ctx fuel (third pr grind cfg) 2 (inputs ctx pr spec a).third
      (a.cache2 py) y v ry z h rz pz ∧
    FinalRound step start w slots ctx fuel pr grind base (inputs ctx pr spec a) (a.cache3 pz) z h rz

theorem execution (seen : WhirStageAudit.Draws pr fuel spec msg w (history step q start w).2)
    (all : All step start q slots w)
    (run : Execution step start w slots ctx fuel pr grind base spec msg a) :
    WhirMainConfigured.Execution step start w slots ctx fuel pr grind base spec msg
      (install pr spec (inputs ctx pr spec a)) := by
  let cfg := configured step ctx pr grind base spec (install pr spec (inputs ctx pr spec a))
  obtain ⟨x,y,z,u,v,h,rx,ry,rz,px,py,pz,one,two,three,four⟩ := run
  obtain ⟨hx,lx,sx,locx,keyx⟩ := first step start w ctx fuel pr grind base spec msg a seen one
  obtain ⟨hy,ly,sy,locy,keyy⟩ := middle step start w slots ctx fuel (loc1 pr spec) (schedule pr grind cfg).second 1
    (inputs ctx pr spec a).second (a.cache1 px)
    (fun xs root => (third pr grind base).src (extWord ctx 2 (a.cache2 xs) root 13 4))
    (fun _ _ => rfl) all lx sx ⟨rfl,rfl⟩ locx
    (readWord w ctx pr (loc0 pr spec) 17 a.cache1 a.second keyx) two
  obtain ⟨hz,lz,sz,_,keyz⟩ := middle step start w slots ctx fuel (loc2 pr spec) (third pr grind cfg) 2
    (inputs ctx pr spec a).third (a.cache2 py)
    (fun xs root => (schedule pr grind base).last.src (extWord ctx 3 (a.cache3 xs) root 12 3))
    (fun _ _ => rfl) all ly sy ⟨rfl,rfl⟩ locy
    (readWord w ctx pr (loc1 pr spec) 13 a.cache2 a.third keyy) three
  exact ⟨x,y,z,u,v,h,rx,ry,rz,hx,hy,hz,
    last step start w slots ctx fuel pr grind base (inputs ctx pr spec a) (a.cache3 pz) all lz sz ⟨rfl,rfl⟩
      (readWord w ctx pr (loc2 pr spec) 9 a.cache3 a.last keyz) four⟩

open WhirForkExecution (Check)
open WhirMainStages (Machine)
open WhirVeilAudit (Rounds)

theorem rounds {j m : ℕ} (pow18 : Bool) (seed : Machine j q)
    (marks : Fin 6 → Slot (Check (WhirForkVerifier.Result j)) (Option (WhirForkVerifier.Result j)))
    (prog : Check (WhirForkVerifier.Result j))
    (h : p = m) (payload : Message (WhirStageReader.resize spec h))
    (seen : WhirStageAudit.Draws pr fuel _ payload w
      (history (WhirRepresentative.step j) q prog w).2)
    (all : All (WhirRepresentative.step j) prog q marks w)
    (ok : Rounds pow18 pr q marks fuel _ payload
      (configured (WhirRepresentative.step j) ctx pr (WhirMainStages.bits pow18)
        seed spec (install pr spec (inputs ctx pr spec a))) prog w)
    (run : Execution (WhirRepresentative.step j) prog w marks ctx fuel pr
      (WhirMainStages.bits pow18) seed _ payload a) :
    let cfg := configured (WhirRepresentative.step j) ctx pr (WhirMainStages.bits pow18)
        seed spec (install pr spec (inputs ctx pr spec a))
    WhirMainFold.Chain (WhirRepresentative.step j) prog q
      (schedule pr (WhirMainStages.bits pow18) cfg) w
      (WhirMainInner.node pr (WhirMainStages.bits pow18) cfg (opening _ payload pr)) := by
  subst m
  have derived := execution (WhirRepresentative.step j) prog w marks ctx fuel pr
    (WhirMainStages.bits pow18) seed _ payload a seen all run
  exact WhirMainConfigured.rounds w ctx fuel pr spec (install pr spec (inputs ctx pr spec a)) pow18 seed
    marks prog rfl payload seen ok derived

end
end FormalProof4FHE.HasteBoots.WhirMainCache

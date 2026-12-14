module
public import FormalProof4FHE.HasteBoots.WhirMainCache

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainCarry
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirMainFold (Edge)
open WhirProofLoop (advance challenges post Word Stage Output)
open WhirSharedMachine (shared history)
open WhirSharedSumcheck (State gammaTag)
open WhirProofRounds (key)
open WhirMainReplay (prior)
open WhirMainSegment (chosen position)
open WhirForkExecution (split returned sampled)
open WhirTotalView (view bad prefix_view)
open WhirPriorScalars (Request View back)
open WhirMainTickets (Selected)
open WhirVeilFirst (nextNode expected)
open WhirOpeningRows (constraints drawn unique)
open WhirOodBinding (put row)
open WhirNonceLocator (Locator Correct)
open WhirRowReplay (stride)
open WhirDynamicPlan (Block)
open WhirMainCache (Claims)
noncomputable section

variable {S R : Type} {q g b k d n N : ℕ} (step : S → OracleMachine.Command S R) (start : S)
    (c : Edge S R q b k d n g) (w : World) (round fuel : ℕ) (z : Locator N)

def pos (i : Fin N) := z.offset i - stride c.profile gammaTag

def plan : Fin (c.r+N) → Request :=
  Fin.append c.plan (fun i => ⟨gammaTag,pos c z i⟩)

/-- Use the shift reader at the query prefix. Only weight and sigma
are retained, so the candidate row at slot zero is immaterial. -/
def read (xs : Input) (v : View (c.r+N)) :=
  let i := z.locate xs
  let len := pos c z i
  let old := back c.profile c.plan len (fun j => v (j.castAdd N))
  (c.shifts 0 (xs.take len) old).next (v (Fin.natAdd c.r i))

def block (width fold : ℕ) : Block width fold :=
  ⟨c.r+N,plan c z,fun xs v => (fun _ _ => 0,read c z xs v)⟩

theorem decode {pre post xs : Input} {log : List Observation} {gamma : K}
    (good : w ∉ bad) (loc : Correct z post) (sub : post <+: xs)
    (done : WhirGamma.completed c.profile gammaTag pre post gamma (shared w) log) :
    read c z xs (view c.profile xs (plan c z) w) =
      (c.shifts 0 pre (view c.profile pre c.plan w)).next gamma := by
  obtain ⟨i,len,select⟩ := loc
  have inc := (WhirGateLoop.receipt done).2.trans sub
  have eq : pos c z i = pre.length := by
    rw [pos,len,(WhirGateLoop.receipt done).1,Nat.add_sub_cancel]
  have left : (fun j : Fin c.r => view c.profile xs (plan c z) w (j.castAdd N)) =
      view c.profile xs c.plan w := by
    funext j
    have h : plan c z (j.castAdd N) = c.plan j := by simp only [plan,Fin.append_left]
    exact congrArg (fun r => view c.profile xs (fun _ : Fin 1 => r) w 0) h
  have right : view c.profile xs (plan c z) w (Fin.natAdd c.r i) = gamma := by
    have h : plan c z (Fin.natAdd c.r i) = ⟨gammaTag,pre.length⟩ := by
      simp only [plan,Fin.append_right,eq]
    refine (congrArg (fun r => view c.profile xs (fun _ : Fin 1 => r) w 0) h).trans ?_
    have ready : WhirPriorScalars.Ready c.profile xs
        (fun _ : Fin 1 => ⟨gammaTag,pre.length⟩) w (fun _ => gamma) :=
      fun _ => WhirGatePlan.from_record c.profile (WhirGateLoop.record done rfl sub)
    exact congrFun (WhirMainInitial.recovered c.profile ready) 0
  simp only [read,select xs sub,eq,left,right,← List.prefix_iff_eq_take.mp inc,
    prefix_view c.profile xs c.plan w inc good]

variable {s : State K} {pre : Input} {st : Stage k} {out : Output k} {word : Word b k}

theorem replay (good : w ∉ bad)
    (ok : Selected step start round w fuel c s pre st out word) :
    let a := chosen c w round pre st out word
    let xs := out.reply.queries.post.input
    let last := advance k st.checks out.trace s
    let dst := c.dst a.pre a.view
    c.shifts 0 xs (view c.profile xs c.plan w) =
      constraints c.w a w n d (expected c a) (put last (row dst 0)) ∧
    WhirGamma.completed c.profile gammaTag xs out.reply.post out.reply.gamma
      (shared w) (history step q start w).2 := by
  obtain ⟨a,slot,wire,len,init,_⟩ := ok.layout
  obtain ⟨recs,loop,rest⟩ := split ok.passed
  obtain ⟨rep,ex,ret⟩ := split rest
  obtain rfl := returned ret
  have lower := (WhirAlphaPlan.reads c.profile round fuel loop).1
  have top : post k recs pre <+: key round st.msg (post k recs pre) := List.prefix_append _ _
  have pos' : position c round a.offset = (key round st.msg (post k recs pre)).length := by
    simp only [key,List.length_append,TranscriptFrame.encode_length,List.length_ofFn,
      position,len,WhirMainSegment.length w round fuel c.profile loop]
  have old := WhirMainReplay.earlier c round fuel a loop top good len init
  have qs := lower.trans (top.trans (WhirBlockAccess.point_prefix round fuel ex))
  have req := wire.point
  rw [pos'] at req
  constructor
  · refine congrFun (wire.shift _ qs 0) _ |>.trans ?_
    exact WhirMainExchange.recover step start c w round fuel st.msg (post k recs pre)
      rep word (challenges recs) good ex slot req (prior c round a) _ old 0
  · obtain ⟨_,_,rest⟩ := split ex
    obtain ⟨_,_,rest⟩ := split rest
    obtain ⟨_,hx,ret⟩ := split rest
    obtain rfl := returned ret
    exact sampled _ _ hx

theorem transfer {xs : Input} (resp : Fin (2^b) → K) (good : w ∉ bad)
    (ok : Selected step start round w fuel c s pre st out word)
    (loc : Correct z out.reply.post) (sub : out.reply.post <+: xs)
    (same : let a := chosen c w round pre st out word
            ∀ j : Fin (2^b), j.val ∈ unique a w n → expected c a j = resp j) :
    let a := chosen c w round pre st out word
    Claims (read c z xs (view c.profile xs (plan c z) w))
      (nextNode c w a (advance k st.checks out.trace s) resp out.reply.gamma).state := by
  obtain ⟨shift,done⟩ := replay step start c w round fuel good ok
  let a := chosen c w round pre st out word
  have eq : (fun j => expected c a (drawn a w n j)) = fun j => resp (drawn a w n j) :=
    funext fun j => same _ ((WhirOpeningRows.sampled a w n _).mpr ⟨j,rfl⟩)
  dsimp only
  rw [decode c w z good loc sub done,shift,nextNode]
  unfold constraints
  rw [eq]
  exact ⟨rfl,rfl⟩

open WhirAuthenticatedChain (All Slot)
open WhirMerkleCache (cache)
open WhirMultiProof (Collision extWord ext_binding)
open WhirMainPath (First Later)
open WhirMainSegment (trace)
open WhirOodBinding (Node)
open WhirMainInner (Readers schedule initial corrected)
open WhirStageReader (Spec Message)
open WhirMainStages (opening)
open WhirMainColumns (combined)
open WhirVeilWire (response)
open WhirMainOpenings (answer)
open WhirProofRounds (Queries auth)
open NativeRootMessage (Digest)
open WhirNonceLocator (grow)
open WhirMainConfigured (loc0)

variable {p r : ℕ} (slots : Fin 6 → Slot S R) (ctx pr : Digest)
    (grind : g = 17 ∨ g = 18) (cfg : Readers S R q) (spec : Spec p r) (msg : Message spec)

def Matches (xs : Input) (dst : Node d) :=
  Claims (read c z xs (view c.profile xs (plan c z) w)) dst.state

theorem later {src : Node (d+k)} {before after : Input} {root nextRoot : Digest} {dst : Node d}
    (good : w ∉ bad) (timely : w ∉ WhirSeedPrefix.bad step start q 32)
    (all : All step start q slots w) (size : src.state.size = 2^(d+k))
    (counts : WhirMainTickets.Counts n) (loc : Correct z after)
    (run : Later step start w slots ctx fuel c round src before root dst after nextRoot) :
    Matches c w z after dst := by
  obtain ⟨old,i,stage,output,op,mark,_,ok,opened,eq,rfl,_⟩ := run
  let word := extWord ctx round old root b k
  obtain ⟨tr,shift,_,_,h⟩ := trace step start c w round fuel src.state before stage output word good size
    (WhirMainTickets.valid step start round w fuel c _ _ _ _ _ good timely counts ok)
  have safe := WhirMainOpenings.safe step start w slots all mark opened
  rw [eq]
  apply transfer step start c w round fuel z _ good ok loc (List.prefix_refl _)
  intro _ j hj
  have order := (WhirProofRounds.drawn h.drawOk).2.2.2.1
  rw [h.seed] at order
  have mem : j.val ∈ output.reply.queries.unique := by rw [Queries.unique,order]; exact hj
  let a := chosen c w round before stage output word
  have wordEq : a.word = extWord ctx round old root b k := rfl
  change expected c a j = _
  unfold expected
  rw [wordEq,ext_binding safe (auth step start q w opened) j mem]
  rfl

def firstEnd := grow (loc0 pr spec) pr 0 1 106

theorem first {dst : Node 17} {after : Input} {root : Digest}
    (good : w ∉ bad) (timely : w ∉ WhirSeedPrefix.bad step start q 32)
    (safe : ¬ Collision (cache step start q w))
    (sound : WhirVeilOffsets.Sound pr spec step start q w)
    (draws : WhirStageAudit.Draws pr fuel spec msg w (history step q start w).2)
    (run : First step start w ctx fuel pr grind cfg spec msg dst after root) :
    Matches (schedule pr grind cfg).first w (firstEnd pr spec) after dst := by
  obtain ⟨stage,output,otp,tail,num,groups,cols,tree,y,quot,t,bytes,ok,rows,init,check,eq,_⟩ := run
  let edge := (schedule pr grind cfg).first
  let v := opening spec msg pr
  let word := fun i j => corrected v (WhirFoldTransfer.layout 19 1 (i,j))
  let a := chosen edge w 0 msg.out.second.1 stage output word
  let key := output.reply.queries.post.input
  obtain ⟨tr,shift,sub,postEq,h⟩ := trace step start edge w 0 fuel (initial v) msg.out.second.1
    stage output word good rfl (WhirMainTickets.valid step start 0 w fuel edge _ _ _ _ _
      good timely (Or.inl rfl) ok)
  obtain ⟨opened,done,test⟩ := WhirMainChecks.accepted step start w pr fuel groups cols
    ctx tree key output.reply.post v.tail y quot check
  have loc := (WhirMainLocator.advance (loc0 pr spec) 0 ok.passed
    (WhirMainLocator.start pr spec msg draws bytes)).1
  have ext := (List.prefix_append output.reply.post _).trans (WhirGateLoop.receipt done).2
  rw [postEq] at done
  have authenticated := WhirMainColumns.authenticated groups cols _ ctx tree key pr spec msg
    safe opened rows init
  have early := sub.trans (WhirShiftBytes.queries 19 106 h.drawOk).1
  have verified := sound msg fuel otp tail _ shift after y quot output.reply.gamma t draws
    bytes early h.done done test
  rw [eq]
  apply transfer step start edge w 0 fuel (firstEnd pr spec) _ good ok loc ext
  intro _ j hj
  have hit := WhirVeilWire.sampled h.drawOk
  rw [h.seed] at hit
  exact WhirVeilWire.agrees _ _ y _ a.alpha v authenticated verified j (by rw [hit]; exact hj)

end
end FormalProof4FHE.HasteBoots.WhirMainCarry

module
public import FormalProof4FHE.HasteBoots.WhirProbeAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainWire
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedSumcheck (State)
open WhirMultiProof (Quartic extWord extValue)
open WhirMainFold (Edge)
open WhirOodBinding (Node)
open WhirMainSegment (program chosen)
open WhirVeilFirst (nextNode)
open WhirProofLoop (execute advance post challenges Stage Output update after)
open WhirMainOpenings (answer Final finish)
open WhirMainColumns (Columns combined mask)
open WhirLiftCache (Groups words)
open WhirMainStages (opening)
open WhirStageReader (Spec Message read pre)
open WhirSharedMachine (history)
open WhirForkExecution (Check Passed next split returned guard checked)
open WhirProofRounds (Opening authenticate key)
open WhirMerkleCache (cache)
open WhirVeilWire (Proof response)
open WhirMainInner (Readers schedule corrected initial)
open WhirMainChecks (third batch)
open WhirMainRaw (Round FinalRound full)
open WhirMainReconstruct (build readers)
open WhirRowAddress (addresses Execution)
noncomputable section

variable {S R : Type} {q b k d n g p r m : ℕ}
    (step : S → OracleMachine.Command S R) (start : S) (w : World)
    (ctx : Digest) (fuel : ℕ) (pr : Digest)
    (grind : g = 17 ∨ g = 18) (base : Readers S R q) (spec : Spec p r) (msg : Message spec)

/-- Only the running sumcheck state, transcript and commitment cross a round boundary. -/
structure Cursor where
  state : State K
  input : Input
  root : Digest

variable (c : Edge S R q b k d n g) (round : ℕ)

def shift (s : State K) (st : Stage k) (out : Output k) (resp : Fin (2^b) → K) :=
  (update c.w b k d n st.msg out.reply resp (advance k st.checks out.trace s)).next out.reply.gamma

def middle (st : Stage k) (op : Opening k) (x : Cursor) : Check Cursor :=
  next (program c round fuel x.state x.input st) fun out =>
  next (authenticate ctx x.root round b out.reply.queries.unique op) fun _ =>
    let resp := answer c.w (challenges out.trace) op out.reply.queries (b := b)
    .pure (some ⟨shift c x.state st out resp,out.reply.post,st.msg.nextRoot⟩)

theorem middle_ok (st : Stage k) (op : Opening k) (src : Node (d+k)) (before : Input)
    (root : Digest) {y : Cursor}
    (run : Passed w (history step q start w).2 (middle ctx fuel c round st op ⟨src.state,before,root⟩) y) :
    ∃ dst point, Round step start w ctx fuel c round src before root dst y.input y.root point ∧
      dst.state = y.state := by
  obtain ⟨out,ok,rest⟩ := split run
  obtain ⟨_,auth,ret⟩ := split rest
  obtain rfl := returned ret
  let word := extWord ctx round (cache step start q w) root b k
  let a := chosen c w round before st out word
  let resp := answer c.w a.alpha op out.reply.queries (b := b)
  let dst := nextNode c w a (advance k st.checks out.trace src.state) resp out.reply.gamma
  exact ⟨dst,key round st.msg (after before out),⟨st,out,op,ok,auth,rfl,rfl,rfl,rfl⟩,
    WhirLogReplay.transition fuel c round word resp ok⟩

def last (polys : Fin 3 → WhirPublicRounds.Poly) (proof : Final) (x : Cursor) : Check Unit :=
  next (execute pr 3 fuel 3 polys 0 x.input x.state.sigma) fun recs =>
    let e := advance 3 polys recs x.state
    finish ⟨post 3 recs x.input,pr⟩ proof ctx x.root g (schedule pr grind base).last.w
      (challenges recs) e.weight e.sigma

theorem last_ok (polys : Fin 3 → WhirPublicRounds.Poly) (proof : Final)
    (src : Node 9) (before : Input) (root : Digest)
    (run : Passed w (history step q start w).2
      (last ctx fuel pr grind base polys proof ⟨src.state,before,root⟩) ()) :
    FinalRound step start w ctx fuel pr grind base src before root := by
  obtain ⟨recs,loop,done⟩ := split run
  exact ⟨polys,recs,proof,loop,done⟩

/-- The group layout is supplied by registration. The VEIL vector is read
only up to the number of distinct queried positions in the transcript. -/
structure Wire (G : Groups m r) where
  otp : Quartic
  tail : Fin 228 → Quartic
  first : Stage 1
  columns : Columns G
  tree : Digest
  values : Fin 212 → Quartic
  quot : Fin 227 → Quartic
  second : Stage 4
  op1 : Opening 4
  third : Stage 4
  op2 : Opening 4
  polys : Fin 3 → WhirPublicRounds.Poly
  proof : Final

variable (G : Groups m r) (data : Wire G)

def veil (xs : Input) : Proof xs := fun i => data.values (i.castLE (WhirVeilWire.cap xs))

def first (edge : Edge S R q 19 1 17 106 g) : Check Cursor :=
  let v := opening spec msg pr
  guard (msg.suffix = WhirVeilOffsets.suffix data.otp data.tail ∧ msg.rhs = extValue data.otp) <|
  next (program edge 0 fuel (initial v) msg.out.second.1 data.first) fun out =>
    let xs := out.reply.queries.post.input
    let y := veil G data xs
    next (batch pr fuel G data.columns ctx data.tree xs out.reply.post v.tail y data.quot) fun a =>
      let resp := response xs (combined G data.columns xs msg.out.fold.xs) y edge.w (challenges out.trace)
      .pure (some ⟨shift edge (initial v) data.first out resp,a.1,data.first.msg.nextRoot⟩)

def Bound (old : WhirMultiProof.Cache) :=
  let d := read spec pr (pre spec msg)
  d.word = words G 19 1 old ∧ d.init.1 = mask old ctx data.tree

theorem first_ok (a : WhirMainConfigured.Inputs) {y : Cursor}
    (binding : Bound ctx pr spec msg G data (cache step start q w))
    (run : Passed w (history step q start w).2
      (first ctx fuel pr spec msg G data (schedule pr grind
        (WhirMainReconstruct.config step ctx pr grind base spec a)).first) y) :
    ∃ dst point, WhirRowAddress.First step start w ctx fuel pr grind base spec msg a (addresses G)
      dst y.input y.root point ∧ dst.state = y.state := by
  obtain ⟨⟨bytes,rhs⟩,rest⟩ := checked run
  obtain ⟨out,ok,rest⟩ := split rest
  obtain ⟨⟨post,z⟩,batchOk,ret⟩ := split rest
  obtain rfl := returned ret
  let edge := (schedule pr grind (WhirMainReconstruct.config step ctx pr grind base spec a)).first
  let v := opening spec msg pr
  let xs := out.reply.queries.post.input
  let word := fun i j => corrected v (WhirFoldTransfer.layout 19 1 (i,j))
  let t := chosen edge w 0 msg.out.second.1 data.first out word
  let resp := response xs (combined G data.columns xs msg.out.fold.xs) (veil G data xs) edge.w t.alpha
  let dst := nextNode edge w t (advance 1 data.first.checks out.trace (initial v)) resp out.reply.gamma
  exact ⟨dst,key 0 data.first.msg (after msg.out.second.1 out),
    ⟨data.first,out,data.otp,data.tail,m,G,data.columns,data.tree,veil G data xs,data.quot,z,
      rfl,bytes,rhs,ok,binding.1,binding.2,batchOk,rfl,rfl,rfl⟩,
    WhirLogReplay.transition fuel edge 0 word resp ok⟩

/-- All four rounds run in one oracle program, using only public schedule
parameters and the preceding round's returned cursor. -/
def verify : Check Unit :=
  let sc := schedule pr grind base
  next (first ctx fuel pr spec msg G data sc.first) fun x =>
  next (middle ctx fuel sc.second 1 data.second data.op1 x) fun y =>
  next (middle ctx fuel (third pr grind base) 2 data.third data.op2 y) fun z =>
    last ctx fuel pr grind base data.polys data.proof z

theorem execution (binding : Bound ctx pr spec msg G data (cache step start q w))
    (run : Passed w (history step q start w).2 (verify ctx fuel pr grind base spec msg G data) ()) :
    Execution step start w ctx fuel pr grind base spec msg (addresses G) := by
  let maps := full (cache step start q w)
  let a := build step ctx pr grind base spec maps
  let cfg := readers step ctx pr grind base spec maps
  obtain ⟨⟨s,u,rx⟩,one,rest⟩ := split run
  obtain ⟨x,px,hx,rfl⟩ := first_ok step start w ctx fuel pr grind base spec msg G data a binding one
  obtain ⟨⟨t,v,ry⟩,two,rest⟩ := split rest
  obtain ⟨y,py,hy,rfl⟩ := middle_ok step start w ctx fuel (schedule pr grind cfg).second 1
    data.second data.op1 x u rx two
  obtain ⟨⟨l,h,rz⟩,three,four⟩ := split rest
  obtain ⟨z,pz,hz,rfl⟩ := middle_ok step start w ctx fuel (third pr grind cfg) 2
    data.third data.op2 y v ry three
  exact ⟨x,y,z,u,v,h,rx,ry,rz,px,py,pz,hx,hy,hz,
    last_ok step start w ctx fuel pr grind base data.polys data.proof z h rz four⟩

end
end FormalProof4FHE.HasteBoots.WhirMainWire

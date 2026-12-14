module
public import FormalProof4FHE.HasteBoots.WhirExactReader

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainDemand
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirMainInner (Readers schedule)
open WhirMainChecks (third)
open WhirMultiProof (Cache extWord)
open WhirOodBinding (Node)
open WhirMainSegment (chosen)
open WhirVeilFirst (nextNode)
open WhirProofLoop (advance post challenges)
open WhirMainOpenings (answer attempt)
open WhirStageReader (Spec Message)
open WhirMerkleCache (cache)
open WhirMainCache (FirstRound)
open WhirMainHits (Hits)
open WhirMainReconstruct (Caches build readers)
open WhirJointQueries (positions)
open WhirMainRaw (full)
noncomputable section

structure Request where
  point : Input
  root : Digest
  indices : List ℕ

structure Demand where
  one : Request
  two : Request
  three : Request

variable {S R : Type} {q g p r : ℕ}
    (step : S → OracleMachine.Command S R) (start : S) (w : World)
    (ctx : Digest) (fuel : ℕ) (pr : Digest)
    (grind : g = 17 ∨ g = 18) (base : Readers S R q) (spec : Spec p r) (msg : Message spec)

def Covered (final : Cache) (maps : Caches) (d : Demand) :=
  Hits ctx 1 (maps.one d.one.point) final d.one.root 15 4 d.one.indices ∧
  Hits ctx 2 (maps.two d.two.point) final d.two.root 13 4 d.two.indices ∧
  Hits ctx 3 (maps.three d.three.point) final d.three.root 12 3 d.three.indices


open WhirMainStages (opening)
open WhirMainInner (initial corrected)
open WhirFoldTransfer (layout)
open WhirStageReader (read pre)
open WhirMultiProof (Quartic)
open WhirProofLoop (Stage Output)
open WhirLiftCache (Groups words)
open WhirMainColumns (Columns mask combined)
open WhirVeilWire (Proof response)
open WhirGoldFour (K)
open WhirMainChecks (batch)
open WhirSharedMachine (history)
open WhirForkExecution (Passed)
open WhirMainSegment (program)

def Start (c : WhirMainFold.Edge S R q 19 1 17 106 g) (dst : Node 17) (after : Input) (root : Digest) (point : Input) :=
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


theorem first (c c' : WhirMainFold.Edge S R q 19 1 17 106 g)
    (profile : c.profile = c'.profile) (gen : c.w = c'.w)
    {dst : Node 17} {after : Input} {root : Digest} {pt : Input}
    (run : Start step start w ctx fuel pr spec msg c dst after root pt) :
    ∃ x, Start step start w ctx fuel pr spec msg c' x after root pt ∧ x.state = dst.state := by
  obtain ⟨st,out,otp,tail,num,groups,cols,tree,y,quot,t,bytes,rhs,ok,rows,mask,checked,
    link,rfl,rfl⟩ := run
  let v := opening spec msg pr
  let word := fun i j => corrected v (layout 19 1 (i,j))
  let a := chosen c' w 0 msg.out.second.1 st out word
  let key := out.reply.queries.post.input
  let x := nextNode c' w a (advance 1 st.checks out.trace (initial v))
    (response key (combined groups cols key msg.out.fold.xs) y c'.w a.alpha) out.reply.gamma
  refine ⟨x,⟨st,out,otp,tail,num,groups,cols,tree,y,quot,t,bytes,rhs,?_,rows,mask,checked,
    rfl,rfl,rfl⟩,?_⟩
  · unfold program at ok ⊢
    rwa [← profile]
  · rw [link]
    dsimp only [x,a,nextNode,WhirOpeningRows.constraints,WhirMainSegment.chosen,
      WhirMainExchange.ticket,WhirOpeningRows.drawn]
    rw [gen]

theorem middle {b k d n : ℕ} (c : WhirMainFold.Edge S R q b k d n g)
    (round : ℕ)
    {src : Node (d+k)} {dst : Node d} {before after : Input} {root nextRoot : Digest} {pt : Input}
    (old : Cache) (ok : WhirMainObserved.Round step start w ctx fuel c round old src before root dst after nextRoot pt) :
    ∃ js, Hits ctx round old (cache step start q w) root b k js ∧
      ∀ c' : WhirMainFold.Edge S R q b k d n g, c.profile = c'.profile → c.w = c'.w →
      ∀ sample (x : Node (d+k)), x.state = src.state →
      Hits ctx round sample (cache step start q w) root b k js →
      ∃ y, WhirMainObserved.Round step start w ctx fuel c' round sample x before root y after
        nextRoot pt ∧ y.state = dst.state := by
  obtain ⟨st,out,op,seen,run,auth,eq,rest⟩ := ok
  refine ⟨out.reply.queries.unique,seen,?_⟩
  intro c' profile gen sample x same hit
  let a := chosen c' w round before st out (extWord ctx round sample root b k)
  let y := nextNode c' w a (advance k st.checks out.trace x.state)
    (answer c'.w a.alpha op out.reply.queries) out.reply.gamma
  refine ⟨y,⟨st,out,op,hit,?_,auth,rfl,rest⟩,?_⟩
  · rw [same]
    unfold WhirMainSegment.program at run ⊢
    rwa [← profile]
  · rw [eq]
    dsimp only [y,a,nextNode,WhirOpeningRows.constraints,WhirMainSegment.chosen,
      WhirMainExchange.ticket,WhirOpeningRows.drawn]
    rw [same,gen]

theorem last {src : Node 9} {before : Input} {root : Digest}
    (old : Cache) (ok : WhirMainObserved.FinalRound step start w ctx fuel pr grind base old src before root) :
    ∃ js, Hits ctx 3 old (cache step start q w) root 12 3 js ∧ ∀ sample (x : Node 9), x.state = src.state →
      Hits ctx 3 sample (cache step start q w) root 12 3 js →
      WhirMainObserved.FinalRound step start w ctx fuel pr grind base sample x before root := by
  obtain ⟨polys,recs,proof,seen,loop,endOk⟩ := ok
  let tr : Transcript := ⟨post 3 recs before,pr⟩
  let t := attempt w tr proof ctx root old (challenges recs)
  refine ⟨(positions t.seed t.nonce 12 39 w).mergeSort (fun a b => decide (a ≤ b)) |>.dedup,seen,?_⟩
  intro sample x same hit
  refine ⟨polys,recs,proof,hit,?_,?_⟩
  · rwa [same]
  · rw [same]
    exact endOk

theorem changeFirst (a : WhirMainConfigured.Inputs) (dst : Node 17) (after : Input)
    (root : Digest) (pt : Input) :
    FirstRound step start w ctx fuel pr grind base spec msg a dst after root pt ↔
    Start step start w ctx fuel pr spec msg
      (schedule pr grind (WhirMainConfigured.configured step ctx pr grind base spec
        (WhirMainInitial.install pr spec (WhirMainCache.inputs ctx pr spec a)))).first dst after root pt :=
  Iff.rfl


def Replay (cfg : Readers S R q) (maps : Caches) :=
  ∃ x y z u v h rx ry rz px py pz,
    Start step start w ctx fuel pr spec msg (schedule pr grind cfg).first x u rx px ∧
    WhirMainObserved.Round step start w ctx fuel (schedule pr grind cfg).second 1
      (maps.one px) x u rx y v ry py ∧
    WhirMainObserved.Round step start w ctx fuel (third pr grind cfg) 2
      (maps.two py) y v ry z h rz pz ∧
    WhirMainObserved.FinalRound step start w ctx fuel pr grind base (maps.three pz) z h rz

open WhirRootReader (digest digest_eq)

def Anchored (d : Demand) :=
  digest d.one.point = d.one.root ∧ digest d.two.point = d.two.root ∧
  digest d.three.point = d.three.root

theorem assemble (cfg : Readers S R q) (old : Caches)
    (run : Replay step start w ctx fuel pr grind base spec msg cfg old) :
    ∃ d, Anchored d ∧ Covered ctx (cache step start q w) old d ∧ ∀ cfg' maps, Covered ctx (cache step start q w) maps d →
      Replay step start w ctx fuel pr grind base spec msg cfg' maps := by
  obtain ⟨x,y,z,u,v,h,rx,ry,rz,px,py,pz,one,two,three,four⟩ := run
  obtain ⟨js,ok1,m1⟩ := middle step start w ctx fuel (schedule pr grind cfg).second 1 (old.one px) two
  obtain ⟨ks,ok2,m2⟩ := middle step start w ctx fuel (third pr grind cfg) 2 (old.two py) three
  obtain ⟨ls,ok3,m3⟩ := last step start w ctx fuel pr grind base (old.three pz) four
  refine ⟨⟨⟨px,rx,js⟩,⟨py,ry,ks⟩,⟨pz,rz,ls⟩⟩,?_,⟨ok1,ok2,ok3⟩,?_⟩
  · obtain ⟨st,out,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := one
    obtain ⟨a,u,_,_,_,_,_,_,rfl,rfl⟩ := two
    obtain ⟨b,v,_,_,_,_,_,_,rfl,rfl⟩ := three
    exact ⟨digest_eq _ _ _,digest_eq _ _ _,digest_eq _ _ _⟩
  rintro cfg' maps ⟨hx,hy,hz⟩
  obtain ⟨x',beginOk,sx⟩ := first step start w ctx fuel pr spec msg
    (schedule pr grind cfg).first (schedule pr grind cfg').first
    rfl rfl one
  obtain ⟨y',mid,sy⟩ := m1 (schedule pr grind cfg').second rfl rfl (maps.one px) x' sx hx
  obtain ⟨z',late,sz⟩ := m2 (third pr grind cfg') rfl rfl (maps.two py) y' sy hy
  exact ⟨x',y',z',u,v,h,rx,ry,rz,px,py,pz,beginOk,mid,late,m3 (maps.three pz) z' sz hz⟩

def Valid (d : Demand) :=
  Anchored d ∧ ∀ maps, Covered ctx (cache step start q w) maps d →
    WhirMainObserved.Execution step start w ctx fuel pr grind base spec msg maps

theorem characterize (old : Caches) :
    WhirMainObserved.Execution step start w ctx fuel pr grind base spec msg old ↔
    ∃ d, Valid step start w ctx fuel pr grind base spec msg d ∧
      Covered ctx (cache step start q w) old d := by
  refine ⟨fun run => ?_,fun ⟨_,h,c⟩ => h.2 old c⟩
  let cfg := readers step ctx pr grind base spec old
  have prev : Replay step start w ctx fuel pr grind base spec msg cfg old := by
    unfold WhirMainObserved.Execution at run
    dsimp only at run
    simp only [changeFirst] at run
    exact run
  obtain ⟨d,roots,cov,hd⟩ := assemble step start w ctx fuel pr grind base spec msg cfg old prev
  refine ⟨d,⟨roots,fun maps h => ?_⟩,cov⟩
  unfold WhirMainObserved.Execution
  dsimp only
  simp only [changeFirst]
  exact hd (readers step ctx pr grind base spec maps) maps h

/-- A single witness for the raw execution fixes the three requests.
Rebuilding the destination roots does not change the arithmetic state. -/
theorem requests (run : WhirMainRaw.Execution step start w ctx fuel pr grind base spec msg) :
    ∃ d, Anchored d ∧ ∀ maps, Covered ctx (cache step start q w) maps d →
      WhirMainObserved.Execution step start w ctx fuel pr grind base spec msg maps := by
  obtain ⟨d,h,_⟩ := (characterize step start w ctx fuel pr grind base spec msg _).mp
    (WhirMainRaw.complete step start w ctx fuel pr grind base spec msg run)
  exact ⟨d,h⟩

end
end FormalProof4FHE.HasteBoots.WhirMainDemand

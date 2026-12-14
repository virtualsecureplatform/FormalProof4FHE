module
public import FormalProof4FHE.HasteBoots.WhirChosenAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLogReplay
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirSharedMachine (history shared)
open WhirMerkleCache (cache past stable)
open WhirForkExecution (Check Passed split returned)
open WhirMainFold (Edge)
open WhirMainSegment (chosen program)
open WhirMainInner (Readers schedule initial corrected)
open WhirMainStages (opening)
open WhirMainCache (FirstRound inputs)
open WhirMainConfigured (Inputs configured)
open WhirMainInitial (install)
open WhirMainReconstruct (Caches readers build)
open WhirMainChecks (third)
open WhirMainObserved (Round FinalRound Execution)
open WhirMultiProof (Cache extWord)
open WhirStageReader (Spec Message)
open WhirVeilFirst (nextNode)
open WhirOodBinding (Node)
open WhirGoldFour (K)
open WhirProofLoop (Stage Output Word update indexed advance challenges)
open WhirProofRounds (drawn)
open WhirSharedSumcheck (State)
open WhirOpeningRows (constraints)
open WhirMainOpenings (answer attempt finish)
open WhirJointQueries (positions)
noncomputable section

variable {S R : Type} {q b k d n g p r : ℕ}
    (step : S → OracleMachine.Command S R) (start : S)
    {u v : World} (ctx : Digest) (fuel : ℕ) (pr : Digest)
    (grind : g = 17 ∨ g = 18) (base : Readers S R q) (spec : Spec p r) (msg : Message spec)
    (c : Edge S R q b k d n g) (round : ℕ)

theorem passed {A : Type} {prog : Check A} {out : A}
    (eq : (past step start q u).run = (past step start q v).run)
    (h : Passed u (history step q start u).2 prog out) :
    Passed v (history step q start v).2 prog out := by
  have hist := (stable step start (le_refl q) v u eq).1
  have truth := (OracleProgram.run_replay (OracleMachine.take step q start)).truthful (shared v)
  have same := (OracleProgram.run_replay prog).replay (shared u) (shared v) (fun obs mem =>
    truth obs (by
      change obs ∈ (history step q start v).2
      rw [← hist]
      exact h.2.subset mem))
  rw [Passed,same,← hist]
  exact h

theorem transition {log : List Observation} {s : State K} {before : Input}
    {st : Stage k} {out : Output k} (word : Word b k) (resp : Fin (2^b) → K)
    (ok : Passed u log (program c round fuel s before st) out) :
    let a := chosen c u round before st out word
    let e := advance k st.checks out.trace s
    (nextNode c u a e resp out.reply.gamma).state =
      (update c.w b k d n st.msg out.reply resp e).next out.reply.gamma := by
  obtain ⟨recs,_,rest⟩ := split ok
  obtain ⟨rep,ex,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨_,_,rest⟩ := split ex
  obtain ⟨queries,hq,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  have he : queries = rep.queries := congrArg WhirProofRounds.Reply.queries (returned ret)
  have order := (drawn hq).2.2.2.1
  rw [he,WhirJointQueries.positions_eq] at order
  dsimp only
  rw [update,order,indexed]
  rfl

def Fixed := ∀ xs a b, c.dst xs a = c.dst xs b

theorem node {s : State K} {before : Input} {st : Stage k} {out : Output k}
    (word : Word b k) (resp : Fin (2^b) → K)
    (eq : (past step start q u).run = (past step start q v).run) (fixed : Fixed c)
    (ok : Passed u (history step q start u).2 (program c round fuel s before st) out) :
    let e := advance k st.checks out.trace s
    nextNode c u (chosen c u round before st out word) e resp out.reply.gamma =
    nextNode c v (chosen c v round before st out word) e resp out.reply.gamma := by
  have same := (transition fuel c round word resp ok).trans
    (transition fuel c round word resp (passed step start eq ok)).symm
  exact congrArg₂ WhirOodBinding.Node.mk (fixed _ _ _) same

theorem first (a : Inputs) {dst : Node 17} {after : Input} {root : Digest} {pt : Input}
    (eq : (past step start q u).run = (past step start q v).run)
    (ok : FirstRound step start u ctx fuel pr grind base spec msg a dst after root pt) :
    FirstRound step start v ctx fuel pr grind base spec msg a dst after root pt := by
  obtain ⟨st,out,otp,tail,num,groups,cols,tree,y,quot,t,bytes,rhs,run,rows,mask,checked,
    link,rootEq,ptEq⟩ := ok
  have same := (stable step start (le_refl q) v u eq).2
  rw [same] at rows mask
  let word := fun i j => corrected (opening spec msg pr) (WhirFoldTransfer.layout 19 1 (i,j))
  refine ⟨st,out,otp,tail,num,groups,cols,tree,y,quot,t,bytes,rhs,passed step start eq run,
    rows,mask,passed step start eq checked,link.trans ?_,rootEq,ptEq⟩
  exact node step start fuel _ 0 word _ eq (fun _ _ _ => rfl) run

theorem middle (sample : Cache) {src : Node (d+k)} {before after : Input} {root nextRoot : Digest}
    {dst : Node d} {point : Input}
    (eq : (past step start q u).run = (past step start q v).run) (fixed : Fixed c)
    (ok : Round step start u ctx fuel c round sample src before root dst after nextRoot point) :
    Round step start v ctx fuel c round sample src before root dst after nextRoot point := by
  obtain ⟨st,out,op,hit,run,auth,link,rest⟩ := ok
  rw [(stable step start (le_refl q) v u eq).2] at hit
  exact ⟨st,out,op,hit,passed step start eq run,passed step start eq auth,
    link.trans (node step start fuel c round (extWord ctx round sample root b k)
      (answer c.w (challenges out.trace) op out.reply.queries) eq fixed run),rest⟩

theorem last (sample : Cache) {src : Node 9} {before : Input} {root : Digest}
    (eq : (past step start q u).run = (past step start q v).run)
    (ok : FinalRound step start u ctx fuel pr grind base sample src before root) :
    FinalRound step start v ctx fuel pr grind base sample src before root := by
  obtain ⟨polys,recs,proof,hit,loop,run⟩ := ok
  refine ⟨polys,recs,proof,?_,passed step start eq loop,passed step start eq run⟩
  obtain ⟨qs,draw,_⟩ := split run
  have hd := drawn draw
  have hd' := drawn (passed step start eq draw)
  have same := (stable step start (le_refl q) v u eq).2
  dsimp only [attempt] at hit ⊢
  rw [← hd'.1,← hd'.2.2.2.1,← same]
  rwa [← hd.1,← hd.2.2.2.1] at hit

theorem execution (maps : Caches) (eq : (past step start q u).run = (past step start q v).run)
    (ok : Execution step start u ctx fuel pr grind base spec msg maps) :
    Execution step start v ctx fuel pr grind base spec msg maps := by
  let cfg := readers step ctx pr grind base spec maps
  obtain ⟨x,y,z,a,b,h,rx,ry,rz,px,py,pz,one,two,three,four⟩ := ok
  exact ⟨x,y,z,a,b,h,rx,ry,rz,px,py,pz,
    first step start ctx fuel pr grind base spec msg _ eq one,
    middle step start ctx fuel (schedule pr grind cfg).second 1 _ eq (fun _ _ _ => rfl) two,
    middle step start ctx fuel (third pr grind cfg) 2 _ eq (fun _ _ _ => rfl) three,
    last step start ctx fuel pr grind base _ eq four⟩

theorem raw_iff :
    WhirMainRaw.Execution step start u ctx fuel pr grind base spec msg ↔
    Execution step start u ctx fuel pr grind base spec msg
      (WhirMainRaw.full (cache step start q u)) := by
  refine ⟨WhirMainRaw.complete step start u ctx fuel pr grind base spec msg,?_⟩
  rintro ⟨x,y,z,a,b,h,rx,ry,rz,px,py,pz,one,two,three,four⟩
  obtain ⟨s,t,o,_,checks⟩ := two
  obtain ⟨s',t',o',_,checks'⟩ := three
  obtain ⟨polys,recs,proof,_,endOk⟩ := four
  exact ⟨x,y,z,a,b,h,rx,ry,rz,px,py,pz,one,
    ⟨s,t,o,checks⟩,⟨s',t',o',checks'⟩,polys,recs,proof,endOk⟩

theorem raw (eq : (past step start q u).run = (past step start q v).run)
    (ok : WhirMainRaw.Execution step start u ctx fuel pr grind base spec msg) :
    WhirMainRaw.Execution step start v ctx fuel pr grind base spec msg := by
  rw [raw_iff] at ok ⊢
  rw [(stable step start (le_refl q) v u eq).2] at ok
  exact execution step start ctx fuel pr grind base spec msg _ eq ok

end
end FormalProof4FHE.HasteBoots.WhirLogReplay

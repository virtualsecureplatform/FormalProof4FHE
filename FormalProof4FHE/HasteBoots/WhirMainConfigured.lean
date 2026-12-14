module
public import FormalProof4FHE.HasteBoots.WhirVeilAudit
public import FormalProof4FHE.HasteBoots.WhirMainRouting
public import FormalProof4FHE.HasteBoots.WhirMainLocator
public import FormalProof4FHE.HasteBoots.WhirMainPath
public import FormalProof4FHE.HasteBoots.WhirRootReader

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainConfigured
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirMainInner (Readers schedule corrected initial)
open WhirMainChecks (third batch)
open WhirMainRouting (readers lastReader lastPick install select lastSelected)
open WhirMainLocator (afterBatch)
open WhirNonceLocator (grow Locator Correct)
open WhirDynamicPlan (Block count)
open WhirPriorScalars (View)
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
noncomputable section

variable {S R : Type} {q b k d n g p r N : ℕ}
    (step : S → OracleMachine.Command S R) (start : S) (w : World)
    (slots : Fin 6 → Slot S R) (ctx : Digest) (fuel : ℕ) (pr : Digest)
    (grind : g = 17 ∨ g = 18) (base : Readers S R q) (spec : Spec p r) (msg : Message spec)

def loc0 := WhirMainLocator.initial pr spec
def loc1 := afterBatch (grow (loc0 pr spec) pr 0 1 106) pr
def loc2 := grow (loc1 pr spec) pr 1 4 106
def loc3 := grow (loc2 pr spec) pr 2 4 59

structure Inputs where
  first : Block 19 1
  second : Block 15 4
  third : Block 13 4
  last : Block 12 3
  cache1 : Input → Cache
  cache2 : Input → Cache
  cache3 : Input → Cache

variable (a : Inputs)

def dst1 (xs : Input) (_ : View (count 1 a.first)) :=
  (schedule pr grind base).second.src (extWord ctx 1 (a.cache1 xs) (digest xs) 15 4)
def dst2 (xs : Input) (_ : View (count (4*213) a.second)) :=
  (third pr grind base).src (extWord ctx 2 (a.cache2 xs) (digest xs) 13 4)
def dst3 (xs : Input) (_ : View (count (4*213*4) a.third)) :=
  (schedule pr grind base).last.src (extWord ctx 3 (a.cache3 xs) (digest xs) 12 3)

/-- Only the public geometry is used from the template. All readers
and selectors are replaced by functions of the available history. -/
def configured : Readers S R q :=
  let sc := schedule pr grind base
  ⟨readers step sc.first 0 (loc0 pr spec) a.first (dst1 ctx pr grind base a),
   readers step sc.second 1 (loc1 pr spec) a.second (dst2 ctx pr grind base a),
   readers step (third pr grind base) 2 (loc2 pr spec) a.third (dst3 ctx pr grind base a),
   lastReader (loc3 pr spec) sc.last a.last,lastPick step (loc3 pr spec) sc.last a.last⟩

theorem independent (other : Readers S R q) :
    configured step ctx pr grind base spec a = configured step ctx pr grind other spec a := rfl

variable (c : Edge S R q b k d n g) (round : ℕ)
    (z : Locator N) (data : Block b k) (target : Input → View (count N data) → Root d)

def Middle (src : Node (d+k)) (before : Input) (root : Digest)
    (dst : Node d) (after : Input) (nextRoot : Digest) :=
  ∃ (old : Cache) (i : Fin 6) (st : Stage k) (out : Output k) (op : Opening k),
    let word := extWord ctx round old root b k
    let a := chosen c w round before st out word
    snapshot step start q (slots i) w = ⟨ctx,root,old,b⟩ ∧
    src.root = c.src word ∧
    data.init before (view c.profile before data.prior w) = (word,src.state) ∧
    Passed w (history step q start w).2 (program c round fuel src.state before st) out ∧
    Passed w (history step q start w).2
      (authenticate ctx root round b out.reply.queries.unique op) () ∧
    dst = nextNode c w a (advance k st.checks out.trace src.state)
      (answer c.w a.alpha op out.reply.queries) out.reply.gamma ∧
    after = out.reply.post ∧ nextRoot = st.msg.nextRoot

theorem proceed {src : Node (d+k)} {before after : Input} {root nextRoot : Digest} {dst : Node d}
    (loc : Correct z before)
    (run : Middle step start w slots ctx fuel (install step c round z data target) round data
      src before root dst after nextRoot) :
    Later step start w slots ctx fuel (install step c round z data target) round
      src before root dst after nextRoot ∧ Correct (grow z c.profile round k n) after := by
  obtain ⟨old,i,st,out,op,mark,link,init,ok,auth,eq,rfl,rfl⟩ := run
  have pass : Passed w (history step q start w).2 (program c round fuel src.state before st) out := ok
  exact ⟨⟨old,i,st,out,op,mark,link,select step start c round z data target loc init pass,
    auth,eq,rfl,rfl⟩,(WhirMainLocator.advance z round pass loc).1⟩

def Begin (dst : Node 17) (after : Input) (root : Digest) :=
  let c := (schedule pr grind (configured step ctx pr grind base spec a)).first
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
    a.first.init before (view pr before a.first.prior w) = (word,initial v) ∧
    Passed w (history step q start w).2 (program c 0 fuel (initial v) before st) out ∧
    reader.word = words groups 19 1 (cache step start q w) ∧
    reader.init.1 = mask (cache step start q w) ctx tree ∧
    Passed w (history step q start w).2
      (batch pr fuel groups cols ctx tree key out.reply.post v.tail y quot) (after,z) ∧
    dst = nextNode c w ticket (advance 1 st.checks out.trace (initial v))
      (response key (combined groups cols key msg.out.fold.xs) y c.w ticket.alpha) out.reply.gamma ∧
    root = st.msg.nextRoot

def End (src : Node 9) (before : Input) (root : Digest) :=
  let c := (schedule pr grind base).last
  ∃ (old : Cache) (i : Fin 6) (polys : Fin 3 → WhirPublicRounds.Poly)
    (recs : Record 3) (proof : Final),
    let word := extWord ctx 3 old root 12 3
    let tr : Transcript := ⟨post 3 recs before,pr⟩
    let e := advance 3 polys recs src.state
    snapshot step start q (slots i) w = ⟨ctx,root,old,12⟩ ∧
    src.root = c.src word ∧
    Passed w (history step q start w).2 (execute pr 3 fuel 3 polys 0 before src.state.sigma) recs ∧
    a.last.init before (view pr before a.last.prior w) = (word,src.state) ∧
    Passed w (history step q start w).2
      (finish tr proof ctx root g c.w (challenges recs) e.weight e.sigma) ()

theorem beginOk {dst : Node 17} {after : Input} {root : Digest}
    (seen : WhirStageAudit.Draws pr fuel spec msg w (history step q start w).2)
    (run : Begin step start w ctx fuel pr grind base spec msg a dst after root) :
    First step start w ctx fuel pr grind (configured step ctx pr grind base spec a)
      spec msg dst after root ∧ Correct (loc1 pr spec) after := by
  obtain ⟨st,out,otp,tail,num,groups,cols,tree,y,quot,t,bytes,init,ok,rows,maskEq,
    checked,eq,rootEq⟩ := run
  have loc := WhirMainLocator.start pr spec msg seen bytes
  let v := opening spec msg pr
  let c := (schedule pr grind base).first
  have pass : Passed w (history step q start w).2
      (program c 0 fuel (initial v) msg.out.second.1 st) out := ok
  have selected := select step start c 0 (loc0 pr spec) a.first (dst1 ctx pr grind base a)
    loc init pass
  obtain ⟨growOk,sub,len⟩ := WhirMainLocator.advance (loc0 pr spec) 0 pass loc
  have done := (WhirMainChecks.accepted step start w pr fuel groups cols ctx tree
    out.reply.queries.post.input out.reply.post v.tail y quot checked).2.1
  exact ⟨⟨st,out,otp,tail,num,groups,cols,tree,y,quot,t,bytes,selected,rows,maskEq,
    checked,eq,rootEq⟩,WhirMainLocator.batch _ pr growOk sub len done⟩

theorem endOk {src : Node 9} {before : Input} {root : Digest}
    (loc : Correct (loc3 pr spec) before)
    (run : End step start w slots ctx fuel pr grind base a src before root) :
    Last step start w slots ctx fuel pr grind (configured step ctx pr grind base spec a)
      src before root := by
  obtain ⟨old,i,polys,recs,proof,mark,link,loop,init,ok⟩ := run
  exact ⟨old,i,polys,recs,proof,mark,link,loop,
    lastSelected step (loc3 pr spec) (schedule pr grind base).last a.last (q := q) loc init,ok⟩

def Execution :=
  let cfg := configured step ctx pr grind base spec a
  ∃ x y z' u v h rx ry rz,
    Begin step start w ctx fuel pr grind base spec msg a x u rx ∧
    Middle step start w slots ctx fuel (schedule pr grind cfg).second 1 a.second x u rx y v ry ∧
    Middle step start w slots ctx fuel (third pr grind cfg) 2 a.third y v ry z' h rz ∧
    End step start w slots ctx fuel pr grind base a z' h rz

theorem path (seen : WhirStageAudit.Draws pr fuel spec msg w (history step q start w).2)
    (run : Execution step start w slots ctx fuel pr grind base spec msg a) :
    Path step start w slots ctx fuel pr grind (configured step ctx pr grind base spec a) spec msg := by
  obtain ⟨x,y,z',u,v,h,rx,ry,rz,one,two,three,four⟩ := run
  obtain ⟨hx,lx⟩ := beginOk step start w ctx fuel pr grind base spec msg a seen one
  obtain ⟨hy,ly⟩ := proceed step start w slots ctx fuel (schedule pr grind base).second 1
    (loc1 pr spec) a.second (dst2 ctx pr grind base a) lx two
  obtain ⟨hz,lz⟩ := proceed step start w slots ctx fuel (third pr grind base) 2
    (loc2 pr spec) a.third (dst3 ctx pr grind base a) ly three
  exact ⟨x,y,z',u,v,h,rx,ry,rz,hx,hy,hz,
    endOk step start w slots ctx fuel pr grind base spec a lz four⟩

theorem resize {m : ℕ} (h : p = m) :
    configured step ctx pr grind base (WhirStageReader.resize spec h) a =
      configured step ctx pr grind base spec a := by
  subst m
  rfl

open WhirForkExecution (Check)
open WhirMainStages (Machine)
open WhirVeilAudit (Rounds)

theorem rounds {j m : ℕ} (pow18 : Bool) (seed : Machine j q)
    (marks : Fin 6 → Slot (Check (WhirForkVerifier.Result j)) (Option (WhirForkVerifier.Result j)))
    (prog : Check (WhirForkVerifier.Result j))
    (h : p = m) (payload : Message (WhirStageReader.resize spec h))
    (seen : WhirStageAudit.Draws pr fuel _ payload w
      (history (WhirRepresentative.step j) q prog w).2)
    (ok : Rounds pow18 pr q marks fuel _ payload
      (configured (WhirRepresentative.step j) ctx pr (WhirMainStages.bits pow18) seed spec a) prog w)
    (run : Execution (WhirRepresentative.step j) prog w marks ctx fuel pr
      (WhirMainStages.bits pow18) seed _ payload a) :
    let cfg := configured (WhirRepresentative.step j) ctx pr (WhirMainStages.bits pow18) seed spec a
    WhirMainFold.Chain (WhirRepresentative.step j) prog q
      (schedule pr (WhirMainStages.bits pow18) cfg) w
      (WhirMainInner.node pr (WhirMainStages.bits pow18) cfg (opening _ payload pr)) := by
  have route := path (WhirRepresentative.step j) prog w marks ctx fuel pr
    (WhirMainStages.bits pow18) seed _ payload a seen run
  rw [resize _ _ _ _ _ _ _ h] at route
  exact ok (Or.inr ⟨ctx,route⟩)

end
end FormalProof4FHE.HasteBoots.WhirMainConfigured

module
public import FormalProof4FHE.HasteBoots.WhirMainCarry

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainReconstruct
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
open WhirAuthenticatedChain (Slot snapshot)
open WhirForkExecution (Passed)
open WhirProofRounds (Opening authenticate)
open WhirMerkleCache (cache)
open WhirAuthenticatedChain (All)
open WhirMainConfigured (Inputs configured)
open WhirMainInitial (install)
open WhirProofRounds (key)
open WhirMainConfigured (loc0 loc1 loc2 loc3 dst2 dst3)
open WhirMainCache (inputs FirstRound Window Claims readWord)
open WhirMainCarry (block firstEnd)
open WhirMultiProof (Collision)
noncomputable section

variable {S R : Type} {q b k d n g p r : ℕ}
    (step : S → OracleMachine.Command S R) (start : S) (w : World)
    (slots : Fin 6 → Slot S R) (ctx : Digest) (fuel : ℕ) (pr : Digest)
    (grind : g = 17 ∨ g = 18) (base : Readers S R q) (spec : Spec p r) (msg : Message spec)

structure Caches where
  one : Input → Cache
  two : Input → Cache
  three : Input → Cache

variable (maps : Caches)

/-- Future slots are replaced in order. Earlier rounds never use these values. -/
def blank (b k : ℕ) : Block b k :=
  ⟨0,Fin.elim0,fun _ _ => (fun _ _ => 0,⟨0,fun _ => 0,fun _ => 0,0⟩)⟩

def seed : Inputs :=
  ⟨WhirMainInitial.block pr spec,blank 15 4,blank 13 4,blank 12 3,
    maps.one,maps.two,maps.three⟩

def config (a : Inputs) :=
  configured step ctx pr grind base spec (install pr spec (inputs ctx pr spec a))

def second : Inputs :=
  let a := seed pr spec maps
  let c := (schedule pr grind (config step ctx pr grind base spec a)).first
  { a with second := block c (firstEnd pr spec) 15 4 }

def thirdInput : Inputs :=
  let a := second step ctx pr grind base spec maps
  let c := (schedule pr grind (config step ctx pr grind base spec a)).second
  { a with third := block c (loc2 pr spec) 13 4 }

def build : Inputs :=
  let a := thirdInput step ctx pr grind base spec maps
  let c := third pr grind (config step ctx pr grind base spec a)
  { a with last := block c (loc3 pr spec) 12 3 }

/-- Each round reads only earlier transcript data. -/
def readers := config step ctx pr grind base spec (build step ctx pr grind base spec maps)

theorem independent (other : Readers S R q) :
    readers step ctx pr grind base spec maps = readers step ctx pr grind other spec maps := by
  have eq : config step ctx pr grind base spec = config step ctx pr grind other spec :=
    funext fun a => WhirMainConfigured.independent step ctx pr grind base spec
      (install pr spec (inputs ctx pr spec a)) other
  unfold readers build thirdInput second
  rw [eq]

variable (c : Edge S R q b k d n g) (round : ℕ) (sample : Cache)

def Round (src : Node (d+k)) (before : Input) (root : Digest)
    (dst : Node d) (after : Input) (nextRoot : Digest) (point : Input) :=
  ∃ (old : Cache) (i : Fin 6) (st : Stage k) (out : Output k) (op : Opening k),
    let word := extWord ctx round old root b k
    let a := chosen c w round before st out word
    snapshot step start q (slots i) w = ⟨ctx,root,old,b⟩ ∧
    Window step start w q (slots i) old sample root b ∧
    Passed w (history step q start w).2 (program c round fuel src.state before st) out ∧
    Passed w (history step q start w).2
      (authenticate ctx root round b out.reply.queries.unique op) () ∧
    dst = nextNode c w a (advance k st.checks out.trace src.state)
      (answer c.w a.alpha op out.reply.queries) out.reply.gamma ∧
    after = out.reply.post ∧ nextRoot = st.msg.nextRoot ∧
    point = key round st.msg (WhirProofLoop.after before out)

def FinalRound (prefixCache : Cache) (src : Node 9) (before : Input) (root : Digest) :=
  let c := (schedule pr grind base).last
  ∃ (old : Cache) (i : Fin 6) (polys : Fin 3 → WhirPublicRounds.Poly)
    (recs : Record 3) (proof : Final),
    let tr : Transcript := ⟨post 3 recs before,pr⟩
    let e := advance 3 polys recs src.state
    snapshot step start q (slots i) w = ⟨ctx,root,old,12⟩ ∧
    Window step start w q (slots i) old prefixCache root 12 ∧
    Passed w (history step q start w).2 (execute pr 3 fuel 3 polys 0 before src.state.sigma) recs ∧
    Passed w (history step q start w).2
      (finish tr proof ctx root g c.w (challenges recs) e.weight e.sigma) ()

def Execution :=
  let a := build step ctx pr grind base spec maps
  let cfg := readers step ctx pr grind base spec maps
  ∃ x y z u v h rx ry rz px py pz,
    FirstRound step start w ctx fuel pr grind base spec msg a x u rx px ∧
    Round step start w slots ctx fuel (schedule pr grind cfg).second 1
      (maps.one px) x u rx y v ry py ∧
    Round step start w slots ctx fuel (third pr grind cfg) 2
      (maps.two py) y v ry z h rz pz ∧
    FinalRound step start w slots ctx fuel pr grind base (maps.three pz) z h rz

theorem keepSecond (a : Inputs) (t : Block 13 4) (l : Block 12 3) :
    (schedule pr grind (config step ctx pr grind base spec {a with third := t, last := l})).second =
    (schedule pr grind (config step ctx pr grind base spec a)).second := by
  cases a
  rfl

theorem keepThird (a : Inputs) (l : Block 12 3) :
    third pr grind (config step ctx pr grind base spec {a with last := l}) =
    third pr grind (config step ctx pr grind base spec a) := by
  cases a
  rfl

def FromBlock (profile : Digest) (data : Block b k) (xs : Input) (state : WhirSharedSumcheck.State WhirGoldFour.K) :=
  Claims (data.init xs (view profile xs data.prior w)).2 state

theorem fromCarry {N M : ℕ} (z : WhirNonceLocator.Locator N)
    (prev : WhirNonceLocator.Locator M) (width arity j b' k' : ℕ)
    (reader : Input → Cache) (xs : Input) (dst : Node d)
    (ok : WhirMainCarry.Matches c w z xs dst) :
    FromBlock w c.profile
      (WhirMainCache.withWord ctx c.profile prev width arity j reader (block c z b' k'))
      xs dst.state := ok

theorem claim1 (xs : Input) (dst : Node 17) :
    let cfg := readers step ctx pr grind base spec maps
    let data := (inputs ctx pr spec (build step ctx pr grind base spec maps)).second
    WhirMainCarry.Matches (schedule pr grind cfg).first w (firstEnd pr spec) xs dst →
      FromBlock w pr data xs dst.state := by
    intro cfg data h
    let prev := config step ctx pr grind base spec (seed pr spec maps)
    have eq : (schedule pr grind cfg).first = (schedule pr grind prev).first := rfl
    rw [eq] at h
    exact fromCarry w ctx (schedule pr grind prev).first
      (firstEnd pr spec) (loc0 pr spec) 17 1 0 15 4
      maps.one xs dst h

theorem claim2 (xs : Input) (dst : Node 13) :
    let cfg := readers step ctx pr grind base spec maps
    let data := (inputs ctx pr spec (build step ctx pr grind base spec maps)).third
    WhirMainCarry.Matches (schedule pr grind cfg).second w (loc2 pr spec) xs dst →
      FromBlock w pr data xs dst.state := by
    intro cfg data h
    let prev := config step ctx pr grind base spec (second step ctx pr grind base spec maps)
    have eq : (schedule pr grind cfg).second = (schedule pr grind prev).second :=
      keepSecond step ctx pr grind base spec (second step ctx pr grind base spec maps)
        (thirdInput step ctx pr grind base spec maps).third (build step ctx pr grind base spec maps).last
    rw [eq] at h
    exact fromCarry w ctx (schedule pr grind prev).second
      (loc2 pr spec) (loc1 pr spec) 13 4 1 13 4
      maps.two xs dst h

theorem claim3 (xs : Input) (dst : Node 9) :
    let cfg := readers step ctx pr grind base spec maps
    let data := (inputs ctx pr spec (build step ctx pr grind base spec maps)).last
    WhirMainCarry.Matches (third pr grind cfg) w (loc3 pr spec) xs dst →
      FromBlock w pr data xs dst.state := by
    intro cfg data h
    let prev := config step ctx pr grind base spec (thirdInput step ctx pr grind base spec maps)
    have eq : (third pr grind cfg) = (third pr grind prev) :=
      keepThird step ctx pr grind base spec (thirdInput step ctx pr grind base spec maps)
        (build step ctx pr grind base spec maps).last
    rw [eq] at h
    exact fromCarry w ctx (third pr grind prev)
      (loc3 pr spec) (loc2 pr spec) 9 4 2 12 3
      maps.three xs dst h

theorem execution (seen : WhirStageAudit.Draws pr fuel spec msg w (history step q start w).2)
    (good : w ∉ WhirTotalView.bad) (timely : w ∉ WhirSeedPrefix.bad step start q 32)
    (all : All step start q slots w) (safe : ¬ Collision (cache step start q w))
    (sound : WhirVeilOffsets.Sound pr spec step start q w)
    (run : Execution step start w slots ctx fuel pr grind base spec msg maps) :
    WhirMainCache.Execution step start w slots ctx fuel pr grind base spec msg
      (build step ctx pr grind base spec maps) := by
  let a := build step ctx pr grind base spec maps
  let data := inputs ctx pr spec a
  let cfg := readers step ctx pr grind base spec maps
  obtain ⟨x,y,z,u,v,h,rx,ry,rz,px,py,pz,one,two,three,four⟩ := run
  obtain ⟨hx,lx,sx,locx,keyx⟩ := WhirMainCache.first step start w ctx fuel pr grind base spec msg a seen one
  have first := (WhirMainConfigured.beginOk step start w ctx fuel pr grind base spec msg
    (install pr spec data) seen hx).1
  have cx := WhirMainCarry.first step start w fuel ctx pr grind cfg spec msg
    good timely safe sound seen first
  have two' : WhirMainCache.Round step start w slots ctx fuel (schedule pr grind cfg).second 1
      data.second (a.cache1 px) x u rx y v ry py := by
    obtain ⟨old,i,st,out,op,mark,win,ok,auth,eq,endEq,rootEq,point⟩ := two
    exact ⟨old,i,st,out,op,mark,win,
      claim1 step w ctx pr grind base spec maps u x cx,ok,auth,eq,endEq,rootEq,point⟩
  obtain ⟨hy,ly,sy,locy,keyy⟩ := WhirMainCache.middle step start w slots ctx fuel
    (loc1 pr spec) (schedule pr grind cfg).second 1 data.second (a.cache1 px)
    (fun xs root => (third pr grind base).src (extWord ctx 2 (a.cache2 xs) root 13 4))
    (fun _ _ => rfl) all lx sx ⟨rfl,rfl⟩ locx
    (readWord w ctx pr (loc0 pr spec) 17 a.cache1 a.second keyx) two'
  have later := (WhirMainConfigured.proceed step start w slots ctx fuel
    (schedule pr grind base).second 1 (loc1 pr spec) data.second
    (dst2 ctx pr grind base data) locx hy).1
  have cy := WhirMainCarry.later step start (schedule pr grind cfg).second w 1 fuel
    (loc2 pr spec) slots ctx good timely all sx.1 (Or.inl rfl) locy later
  have three' : WhirMainCache.Round step start w slots ctx fuel (third pr grind cfg) 2
      data.third (a.cache2 py) y v ry z h rz pz := by
    obtain ⟨old,i,st,out,op,mark,win,ok,auth,eq,endEq,rootEq,point⟩ := three
    exact ⟨old,i,st,out,op,mark,win,
      claim2 step w ctx pr grind base spec maps v y cy,ok,auth,eq,endEq,rootEq,point⟩
  obtain ⟨hz,_,_,locz,_⟩ := WhirMainCache.middle step start w slots ctx fuel
    (loc2 pr spec) (third pr grind cfg) 2 data.third (a.cache2 py)
    (fun xs root => (schedule pr grind base).last.src (extWord ctx 3 (a.cache3 xs) root 12 3))
    (fun _ _ => rfl) all ly sy ⟨rfl,rfl⟩ locy
    (readWord w ctx pr (loc1 pr spec) 13 a.cache2 a.third keyy) three'
  have finalStep := (WhirMainConfigured.proceed step start w slots ctx fuel
    (third pr grind base) 2 (loc2 pr spec) data.third (dst3 ctx pr grind base data) locy hz).1
  have cz := WhirMainCarry.later step start (third pr grind cfg) w 2 fuel
    (loc3 pr spec) slots ctx good timely all sy.1 (Or.inr (Or.inl rfl)) locz finalStep
  obtain ⟨old,i,polys,recs,proof,mark,win,loop,ok⟩ := four
  exact ⟨x,y,z,u,v,h,rx,ry,rz,px,py,pz,one,two',three',
    old,i,polys,recs,proof,mark,win,loop,
    claim3 step w ctx pr grind base spec maps h z cz,ok⟩

theorem chain {m : ℕ} (h : p = m) (payload : Message (WhirStageReader.resize spec h))
    (seen : WhirStageAudit.Draws pr fuel _ payload w (history step q start w).2)
    (good : w ∉ WhirTotalView.bad) (timely : w ∉ WhirSeedPrefix.bad step start q 32)
    (all : All step start q slots w) (safe : ¬ Collision (cache step start q w))
    (sound : WhirVeilOffsets.Sound pr spec step start q w)
    (run : Execution step start w slots ctx fuel pr grind base _ payload maps) :
    let cfg := readers step ctx pr grind base spec maps
    WhirMainFold.Chain step start q (schedule pr grind cfg) w
      (WhirMainInner.node pr grind cfg (opening _ payload pr)) := by
  subst m
  let a := build step ctx pr grind base spec maps
  have cacheRun := execution step start w slots ctx fuel pr grind base _ payload maps
    seen good timely all safe sound run
  have installed := WhirMainCache.execution step start w slots ctx fuel pr grind base
    _ payload a seen all cacheRun
  have path := WhirMainConfigured.path step start w slots ctx fuel pr grind base
    _ payload (install pr spec (inputs ctx pr spec a)) seen installed
  exact WhirMainPath.chain step start w slots ctx fuel pr grind
    (readers step ctx pr grind base spec maps) _ payload good timely all safe sound seen path

end
end FormalProof4FHE.HasteBoots.WhirMainReconstruct

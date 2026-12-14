module
public import FormalProof4FHE.HasteBoots.WhirMainTickets

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainRouting
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirNonceLocator (Locator Correct)
open WhirMainFold (Edge)
open WhirMainInner (Round)
open WhirDynamicPlan (Block count requests slot initial)
open WhirPriorScalars (View back)
open WhirTotalView (view)
open WhirProofLoop (Word Stage Output indexAt)
open WhirPublicRounds (Replay message)
open WhirMainExchange (Prior)
open WhirSharedSumcheck (Shift State folds)
open WhirMainReplay (Layout)
open WhirMainSegment (program Wiring)
open WhirMainTickets (seedInput pick Selected)
open WhirCosetEvaluation (domain inverses)
open WhirCosetFold (fold)
open WhirFoldTransfer (vertices)
open WhirShiftBytes (evaluation indices)
open WhirOodBinding (row put Root)
open WhirCandidateLedger (Slot)
open WhirSharedMachine (history)
open WhirForkExecution (Passed)
noncomputable section

variable {S R : Type} {q b k d n g N : ℕ} (step : S → OracleMachine.Command S R) (start : S)
    (c : Edge S R q b k d n g) (round : ℕ) (z : Locator N) (p : Block b k)
    (dst : Input → View (count N p) → Root d)

def base (i : Fin N) (xs : Input) (v : View (count N p)) :=
  initial (N := N) p (xs.take (z.offset i))
    (back c.profile (requests c.profile round z p) (z.offset i) v)

def replay (i : Fin N) (xs : Input) (v : View (count N p)) : Replay b (d+k) :=
  let a := base c round z p i xs v
  WhirAlphaReader.scan c.profile round (c.src a.1) xs k (z.offset i)
    (fun l => v (slot p i l.succ)) (vertices (inverses c.w k) a.1) [] a.2

def prior (i : Fin N) (xs : Input) (v : View (count N p)) : Prior b k :=
  ⟨(base c round z p i xs v).1,fun j => v (slot p i j.succ),(replay c round z p i xs v).current⟩

def scan (xs : Input) := replay c round z p (z.locate xs) xs

def shift (i : Fin N) (j : Slot) (xs : Input) (v : View (count N p)) : Shift :=
  let pos := (requests c.profile round z p (slot p i 0)).pos
  let early := back c.profile (requests c.profile round z p) pos v
  let a := prior c round z p i (xs.take pos) early
  let loc := indexAt b n (indices b n xs)
  ⟨d,n+1,Fin.cons (v (slot p i 0)) (fun l => domain (c.w^(2^k)) b (loc l)),
    Fin.cons (evaluation c.profile round pos xs)
      (fun l => fold (inverses c.w k (loc l)) k (a.word (loc l)) a.alpha),
    put a.last (row (dst (xs.take pos) early) j)⟩

/-- Install all possible positions before seeing any transcript. Every
reader selects its own position from the available prefix. -/
def readers : Round S R q b k d where
  r := count N p
  plan := requests c.profile round z p
  read xs v := (scan c round z p xs v).pending
  states j xs v :=
    let a := scan c round z p xs v
    put a.current (folds a.past (row a.src j))
  msg := message
  dst := dst
  pick j h :=
    let i := z.locate (seedInput step c.profile n h)
    pick step c.profile round (requests c.profile round z p) (slot p i 0)
      (prior c round z p i) n j h
  shifts j xs := shift c round z p dst (z.locate xs) j xs

def install : Edge S R q b k d n g :=
  let a := readers step c round z p dst
  {c with r := a.r, plan := a.plan, read := a.read, states := a.states,
          msg := a.msg, dst := a.dst, pick := a.pick, shifts := a.shifts}

def layout (i : Fin N) : Layout (install step c round z p dst) round :=
  ⟨z.offset i,fun j => slot p i j.succ,WhirDynamicPlan.slots c.profile round z p i,
    initial (N := N) p⟩

theorem length (h j l : ℕ) :
    WhirMainSegment.endAt c.profile round h j l = WhirSchedule.finish c.profile round h j l := by
  induction h generalizing j l with
  | zero => rfl
  | succ h ih => rw [WhirMainSegment.endAt,WhirSchedule.finish,ih]

theorem select {pre : Input} {s : State K} {st : Stage k} {out : Output k}
    {word : Word b k} {fuel : ℕ} {w : World}
    (loc : Correct z pre)
    (init : p.init pre (view c.profile pre p.prior w) = (word,s))
    (ok : Passed w (history step q start w).2 (program c round fuel s pre st) out) :
    Selected step start round w fuel (install step c round z p dst) s pre st out word := by
  obtain ⟨i,len,sel⟩ := loc
  refine ⟨ok,layout step c round z p dst i,slot p i 0,?_,len,?_,?_⟩
  · constructor
    · change requests c.profile round z p (slot p i 0) =
        ⟨_,WhirMainSegment.position (install step c round z p dst) round (z.offset i)⟩
      rw [WhirDynamicPlan.point,WhirMainSegment.position,length]
      rfl
    · rfl
    · refine ⟨scan c round z p,rfl,rfl,?_⟩
      intro xs sub
      rw [scan,sel xs sub]
      rfl
    · intro xs sub j
      change shift c round z p dst (z.locate xs) j xs = _
      rw [sel xs sub]
      rfl
  · change initial (N := N) p pre (view c.profile pre (requests c.profile round z p) w) = _
    unfold initial
    have hv : (fun j => view c.profile pre (requests c.profile round z p) w
        (Fin.natAdd (N*(k+1)) j)) = view c.profile pre p.prior w := by
      funext j
      have hs : requests c.profile round z p (Fin.natAdd (N*(k+1)) j) = p.prior j := by
        simp only [requests,Fin.append_right]
      exact congrArg (fun x => view c.profile pre (fun _ : Fin 1 => x) w 0) hs
    rw [hv,init]
  · intro j h sub
    change pre <+: seedInput step c.profile n h at sub
    change pick step c.profile round (requests c.profile round z p)
      (slot p (z.locate (seedInput step c.profile n h)) 0)
      (prior c round z p (z.locate (seedInput step c.profile n h))) n j h =
        pick step c.profile round (requests c.profile round z p) (slot p i 0) (prior c round z p i) n j h
    rw [sel _ sub]

open WhirOodBinding (Config)
open WhirMainTickets (LastSelection finalPick)
open WhirMainInner (Reader)
variable (last : Config 12 3 6 39 g) (pLast : Block 12 3)

def geometry : WhirSchedule.Geometry 12 3 6 39 g :=
  ⟨last.agr,last.cert,last.params,last.check,last.limit,last.w,last.half,last.grind⟩

def terminal := WhirDynamicPlan.config last.profile 3 z pLast (geometry last)

def lastReader : Reader 12 :=
  let a := terminal z last pLast
  ⟨a.r,a.plan,a.read,a.states,a.msg⟩

def lastPick (i : Fin (q+1)) (h : WhirJointQueries.Log (S ⊕ R)) :=
  let j := z.locate (seedInput step last.profile 39 h)
  finalPick step (terminal z last pLast)
    (WhirDynamicPlan.layout last.profile 3 z pLast (geometry last) j) i h

theorem lastSelected {pre : Input} {s : State K} {word : Word 12 3} {w : World}
    (loc : Correct z pre)
    (init : pLast.init pre (view last.profile pre pLast.prior w) = (word,s)) :
    let cfg := terminal z last pLast
    ∃ a : WhirBlockAccess.Layout 3 cfg, ∃ reader,
      WhirDynamicAccess.Local 3 w cfg reader s pre word a ∧
      LastSelection step pre cfg a (lastPick step z last pLast (q := q)) := by
  obtain ⟨i,len,sel⟩ := loc
  refine ⟨_,_,WhirDynamicPlan.installed last.profile 3 z pLast (geometry last)
    w s pre word i len sel init,?_⟩
  intro j h sub
  change pre <+: seedInput step last.profile 39 h at sub
  simp only [lastPick,sel _ sub]

end
end FormalProof4FHE.HasteBoots.WhirMainRouting

module
public import FormalProof4FHE.HasteBoots.WhirSeedTiming
public import FormalProof4FHE.HasteBoots.WhirMainOpenings
public import FormalProof4FHE.HasteBoots.WhirMainSegment
public import FormalProof4FHE.HasteBoots.WhirTicketReplay

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainTickets
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirProofRounds (Message Reply key exchange)
open WhirForkExecution (Passed split returned)
open WhirJointQueries (Seed Nonce Log)
open WhirProofLoop (Word Stage Output challenges after post)
open WhirOodBinding (Ticket coverage Root)
open WhirPriorScalars (Request View)
open WhirTotalView (bad view)
open WhirTicketReplay (point replayed stripped details)
open WhirMainExchange (Prior ticket)
open WhirSharedMachine (history)
open WhirHistoryView (pooled replay)
open WhirAttemptReceipt (Available)
open WhirMainFold (Edge)
open WhirMainSegment (Valid Wiring chosen program position)
open WhirMainReplay (Layout prior)
open WhirSharedSumcheck (State)
noncomputable section

variable {S R : Type} {q b k n g r d : ℕ} (step : S → OracleMachine.Command S R)
    (start : S) (pr : Digest) (round : ℕ) (plan : Fin r → Request)
    (slot : Fin r) (read : Input → View r → Prior b k)

/-- Recover the complete ticket using the prefix ending at the point request.
The point and evaluation are recovered separately from the seed transcript. -/
def build (v : World) (s : Seed) (nonce : Nonce) : Ticket r b k :=
  let xs := s.2.input
  let len := (plan slot).pos
  let x := xs.take len
  let early := view pr x plan v
  let old := read x early
  ⟨s,nonce,old.word,old.alpha,x,early,view pr xs (point len) v 0,
    WhirShiftBytes.evaluation pr round len xs⟩

def pick (num : ℕ) (_ : Fin (q+1)) (h : Log (S ⊕ R)) :=
  let pair := WhirAttemptReceipt.read step pr num (h.1,WhirCompletion.strip h.2)
  build pr round plan slot read (replay h.2) pair.1 pair.2

def seedInput (num : ℕ) (h : Log (S ⊕ R)) :=
  (WhirAttemptReceipt.read step pr num (h.1,WhirCompletion.strip h.2)).1.2.input

variable (w : World) (fuel : ℕ) (c : Edge S R q b k d n g)

theorem cover {beginAt : Input} {m : Message} {pre : Input} {out : Reply} {word : Word b k}
    {alpha : Fin k → K} {last : State K} {j : Fin c.r} {f : Input → View c.r → Prior b k}
    (good : w ∉ bad)
    (ex : Passed w (history step q start w).2 (exchange c.profile round fuel b n g m pre) out)
    (pos : (c.plan j).pos = (key round m pre).length)
    (init : f (key round m pre) (view c.profile (key round m pre) c.plan w) = ⟨word,alpha,last⟩)
    (lower : beginAt <+: pre)
    (sel : ∀ i h, beginAt <+: seedInput step c.profile n h →
      c.pick i h = pick step c.profile round c.plan j f n i h)
    (avail : Available step start q n out.queries.seed m.nonce w) :
    coverage step start q c.dst c.pick n
      (ticket c w round m pre out word alpha) w := by
  obtain ⟨sub,valid,profile,seen,pt,y⟩ := details c.profile round ex good
  let x := key round m pre
  intro i before stop
  obtain ⟨_,eq⟩ := WhirAttemptReceipt.read_eq step start q valid profile seen avail before stop
  filter_upwards [pooled c.profile x c.plan good,
    pooled c.profile out.queries.seed.2.input (point x.length) good] with l vis vz
  have h := replayed step start i n l good
  let v := replay (WhirCompletion.ticket step start i n l w).2
  have early := vis v h
  have got := (congrFun (vz v h) 0).trans pt
  change WhirAttemptReceipt.read step c.profile n (WhirCompletion.full step start i n w) =
    (out.queries.seed,m.nonce) at eq
  have earlyKey : beginAt <+: seedInput step c.profile n (WhirCompletion.ticket step start i n l w) := by
    rw [seedInput,stripped,eq]
    exact lower.trans ((List.prefix_append _ _).trans sub)
  rw [sel _ _ earlyKey,pick,stripped,eq]
  change WhirOodBinding.attempt c.dst (build c.profile round c.plan j f v out.queries.seed m.nonce) = _
  change x <+: out.queries.seed.2.input at sub
  change (c.plan j).pos = x.length at pos
  change f x (view c.profile x c.plan w) = _ at init
  simp only [build,pos,← List.prefix_iff_eq_take.mp sub,early,init,got]
  rw [show WhirShiftBytes.evaluation c.profile round x.length out.queries.seed.2.input = _ from y]
  rfl

variable (s : State K) (pre : Input) (st : Stage k) (out : Output k) (word : Word b k)

def Counts (t : ℕ) := t = 106 ∨ t = 59 ∨ t = 39

theorem available {seed : Seed} {nonce : Nonce} (count : Counts n)
    (safe : w ∉ WhirSeedPrefix.bad step start q 32)
    (issued : WhirSeedTiming.Issued step start q seed w) :
    Available step start q n seed nonce w := by
  obtain ⟨tr,long,rfl,hit⟩ := issued
  apply WhirSeedPrefix.available step start q 32 le_rfl safe hit
  constructor
  · exact (WhirSeedTiming.domain (t := 106) long (Or.inl rfl)).1
  intro s m eq
  have suffix := congrArg WhirScalarPool.suffix eq
  rw [WhirSeedPrefix.key,WhirJointQueries.queryInput,WhirScalarPool.request,
    WhirScalarPool.request] at suffix
  rcases count with rfl|rfl|rfl <;> revert suffix <;> decide +kernel

theorem issued {out : Reply} {m : Message} {before : Input}
    (ex : Passed w (history step q start w).2 (exchange pr round fuel b n g m before) out) :
    WhirSeedTiming.Issued step start q out.queries.seed w := by
  obtain ⟨_,_,rest⟩ := split ex
  obtain ⟨_,ha,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  refine WhirSeedTiming.drawn step start q ?_ ha
  simp only [WhirProofRounds.afterPoint,appendBytes,absorb,List.length_append,
    TranscriptFrame.encode_length]
  omega

/-- Reader positions are fixed by the public layout. The timing
loss is charged once for the whole machine. -/
structure Selected : Prop where
  passed : Passed w (history step q start w).2 (program c round fuel s pre st) out
  layout : ∃ a j, Wiring c round pre a j ∧ a.offset = pre.length ∧
    a.init pre (view c.profile pre c.plan w) = (word,s) ∧
    ∀ i h, pre <+: seedInput step c.profile n h →
      c.pick i h = pick step c.profile round c.plan j (prior c round a) n i h

theorem valid (good : w ∉ bad) (safe : w ∉ WhirSeedPrefix.bad step start q 32)
    (count : Counts n)
    (h : Selected step start round w fuel c s pre st out word) :
    Valid step start c w round fuel s pre st out word := by
  obtain ⟨a,j,wire,len,init,sel⟩ := h.layout
  refine ⟨h.passed,?_,a,j,wire,len,init⟩
  obtain ⟨xs,loop,rest⟩ := split h.passed
  obtain ⟨rep,ex,ret⟩ := split rest
  obtain rfl := returned ret
  have top : post k xs pre <+: key round st.msg (post k xs pre) := List.prefix_append _ _
  have pos : position c round a.offset = (key round st.msg (post k xs pre)).length := by
    simp only [key,List.length_append,TranscriptFrame.encode_length,List.length_ofFn,
      position,len,WhirMainSegment.length w round fuel c.profile loop]
  have old := WhirMainReplay.earlier c round fuel a loop top good len init
  exact cover step start round w fuel c good ex (by rw [wire.point]; exact pos) old
    (WhirAlphaPlan.reads c.profile round fuel loop).1 sel
    (available step start w count safe (issued step start c.profile round w fuel ex))

open WhirMainOpenings (Final commit target finish attempt)
open WhirTicketReplay (beforeSeed polynomial)
open WhirProofLoop (execute Record)
open WhirPublicRounds (Poly)
open WhirJointQueries (seedPhase)
open WhirFoldTransfer (Attempt covered)
open WhirMultiProof (Cache extWord)
open WhirOodBinding (Config)
open WhirPriorScalars (back Ready)
open WhirTotalView (ready prefix_view)

theorem coefficients (tr : Transcript) (p : Final) :
    polynomial (seedPhase (commit p tr) w).run.1.2.input = target p := by
  have sub : (commit p tr).input <+: (seedPhase (commit p tr) w).run.1.2.input :=
    WhirBlockAccess.bytes _ _ _ _
  have pre : beforeSeed (seedPhase (commit p tr) w).run.1.2.input = (commit p tr).input := by
    rw [beforeSeed,seedPhase,WhirNonceOffsets.bytes,Nat.add_sub_cancel]
    exact (List.prefix_iff_eq_take.mp sub).symm
  have vals : WhirAuxWire.tailValues 64 (commit p tr).input =
      fun j => WhirMultiProof.extValue (p.poly j) :=
    WhirAuxWire.decode_tail tr.input (utf8 "WHIR final poly v1") (NativeUsizeMessage.encode 64) p.poly
  funext j
  rw [polynomial,pre,vals,target]

variable (last : Config 12 3 6 39 g) (a : WhirBlockAccess.Layout 3 last)

def finalBuild (v : World) (seed : Seed) (nonce : Nonce) : Attempt 12 3 :=
  let xs := seed.2.input
  let whole := xs.take (WhirSchedule.finish last.profile 3 3 0 a.offset)
  let z := view last.profile whole last.plan v
  let old := a.init (whole.take a.offset) (back last.profile last.plan a.offset z)
  ⟨seed,nonce,old.1,fun j => z (a.idx j),polynomial xs⟩

def finalPick (_ : Fin (q+1)) (h : Log (S ⊕ R)) :=
  let pair := WhirAttemptReceipt.read step last.profile 39 (h.1,WhirCompletion.strip h.2)
  finalBuild last a (replay h.2) pair.1 pair.2

variable (choose : Fin (q+1) → Log (S ⊕ R) → Attempt 12 3)

def LastSelection := ∀ i h, pre <+: seedInput step last.profile 39 h →
  choose i h = finalPick step last a i h

theorem finalCover {checks : Fin 3 → Poly} {xs : Record 3} {p : Final}
    {src : Word 12 3} (seed : Seed) (good : w ∉ bad) (len : a.offset = pre.length)
    (init : a.init pre (view last.profile pre last.plan w) = (src,s))
    (work : Passed w (history step q start w).2 (execute last.profile 3 fuel 3 checks 0 pre s.sigma) xs)
    (select : LastSelection step pre last a choose)
    (avail : Available step start q 39 seed p.nonce w)
    (ok : WhirAttemptKey.Valid seed) (profile : seed.2.profile = last.profile)
    (seen : WhirFirstTouch.Seen (history step q start w).2 seed p.nonce)
    (sub : post 3 xs pre <+: seed.2.input) (poly : polynomial seed.2.input = target p) :
    covered step start q choose 39
      ⟨seed,p.nonce,src,challenges xs,target p⟩ w := by
  have lower := (WhirAlphaPlan.reads last.profile 3 fuel work).1
  have proj : Ready last.profile (post 3 xs pre) (WhirAlphaPlan.plan last.profile 3 3 0 pre.length) w
      (fun j => view last.profile (post 3 xs pre) last.plan w (a.idx j)) := by
    intro j
    rw [← len,← a.slots j]
    exact ready _ _ _ _ good _
  have alpha := WhirBlockAccess.unique proj
    (WhirAlphaPlan.ready last.profile 3 fuel work (List.prefix_refl _))
  intro i before stop
  obtain ⟨_,eq⟩ := WhirAttemptReceipt.read_eq step start q ok profile seen avail before stop
  filter_upwards [pooled last.profile (post 3 xs pre) last.plan good] with l vis
  have h := replayed step start i 39 l good
  let v := replay (WhirCompletion.ticket step start i 39 l w).2
  have early := vis v h
  change WhirAttemptReceipt.read step last.profile 39 (WhirCompletion.full step start i 39 w) =
    (seed,p.nonce) at eq
  have priorKey : pre <+: seedInput step last.profile 39 (WhirCompletion.ticket step start i 39 l w) := by
    rw [seedInput,stripped,eq]
    exact lower.trans sub
  rw [select _ _ priorKey,finalPick,stripped,eq]
  change finalBuild last a v seed p.nonce = _
  simp only [finalBuild,len,← WhirSchedule.length last.profile 3 work,
    ← List.prefix_iff_eq_take.mp sub,early,alpha,poly,← List.prefix_iff_eq_take.mp lower,
    prefix_view _ _ _ _ lower good,init]

theorem terminal {checks : Fin 3 → Poly} {xs : Record 3} {p : Final}
    {ctx root : Digest} {old : Cache} {weight : ℕ → K} {sigma : K}
    (good : w ∉ bad) (len : a.offset = pre.length)
    (init : a.init pre (view last.profile pre last.plan w) = (extWord ctx 3 old root 12 3,s))
    (work : Passed w (history step q start w).2 (execute last.profile 3 fuel 3 checks 0 pre s.sigma) xs)
    (select : LastSelection step pre last a choose)
    (done : Passed w (history step q start w).2
      (finish ⟨post 3 xs pre,last.profile⟩ p ctx root g last.w (challenges xs) weight sigma) ())
    (safe : w ∉ WhirSeedPrefix.bad step start q 32) :
    covered step start q choose 39
      (attempt w ⟨post 3 xs pre,last.profile⟩ p ctx root old (challenges xs)) w := by
  let tr : Transcript := ⟨post 3 xs pre,last.profile⟩
  let seed := (seedPhase (commit p tr) w).run.1
  obtain ⟨_,ha,_⟩ := split done
  have seen := WhirFirstTouch.seen ha
  rw [(WhirProofRounds.drawn ha).1] at seen
  have ok : WhirAttemptKey.Valid seed := WhirAttemptKey.valid _ _
  have profile : seed.2.profile = last.profile := rfl
  have sub : post 3 xs pre <+: seed.2.input :=
    (List.prefix_append _ _).trans (WhirBlockAccess.bytes (commit p tr) _ _ _)
  have origin : WhirSeedTiming.Issued step start q seed w := by
    have h := WhirSeedTiming.drawn step start q (by
      simp only [commit,appendBytes,absorb,List.length_append,TranscriptFrame.encode_length]
      omega) ha
    rwa [(WhirProofRounds.drawn ha).1] at h
  have avail : Available step start q 39 seed p.nonce w :=
    available step start w (Or.inr (Or.inr rfl)) safe origin
  exact finalCover step start w fuel s pre last a choose (p := p) seed good len init work select avail ok
    profile seen sub (coefficients w tr p)

end
end FormalProof4FHE.HasteBoots.WhirMainTickets

module
public import FormalProof4FHE.HasteBoots.WhirHistoryView

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTicketReplay
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirJointQueries (Log Seed Nonce)
open WhirDynamicPlan (Block count requests initial slot slots)
open WhirNonceLocator (Locator Correct)
open WhirProofLoop (Word Record Stage Output challenges post after execute roundProgram)
open WhirProofRounds (key Message exchange Reply afterPoint)
open WhirPriorScalars (View Request Ready back)
open WhirHistoryView (Visible replay)
open WhirSharedMachine (history)
open WhirSharedSumcheck (State)
open WhirGateLoop (record receipt)
open WhirAttemptReceipt (Available Current)
open WhirSchedule (position Geometry)
open WhirOodBinding (Ticket pointTag Root coverage)
open WhirForkExecution (Check Passed split returned sampled)
open WhirTotalView (view bad ready prefix_view)
open WhirBlockAccess (unique)
noncomputable section

variable {N b k d t g fuel : ℕ} (pr : Digest) (round : ℕ) (z : Locator N)
    (p : Block b k)

theorem replayed {S A : Type} (step : S → OracleMachine.Command S A) (st : S)
    (i count m : ℕ) {u : World} (good : u ∉ bad) :
    WhirHistoryView.Consistent (WhirCompletion.pool m u)
      (replay (WhirCompletion.ticket step st i count m u).2) := by
  have hu : WhirHistoryView.Consistent (WhirCompletion.ticket step st i count m u).2 u := by
    refine ⟨good,(ObservationReplay.agrees_append _ _ _).mpr ⟨?_,?_⟩⟩
    · intro o ho
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ho
      change bytes u x 0 (bytes u x 0 m).length = bytes u x 0 m
      rw [show (bytes u x 0 m).length = m from List.length_ofFn]
    intro o ho
    rcases List.mem_cons.mp ho with rfl|mem
    · trivial
    rcases List.mem_append.mp mem with new|old
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp new
      change bytes u x 0 (bytes u x 0 32).length = bytes u x 0 32
      rw [show (bytes u x 0 32).length = 32 from List.length_ofFn]
    exact (WhirHistoryView.actual step st i good).2 o old
  have h := WhirHistoryView.agrees hu
  exact ⟨h.1,fun o ho => h.2 o (List.mem_append_left _ ho)⟩

theorem stripped {S A : Type} (step : S → OracleMachine.Command S A) (st : S)
    (i count m : ℕ) (u : World) :
    let h := WhirCompletion.ticket step st i count m u
    (h.1,WhirCompletion.strip h.2) = WhirCompletion.full step st i count u := by
  simp only [WhirCompletion.ticket,WhirCompletion.strip_pool]

def point (l : ℕ) : Fin 1 → Request := fun _ => ⟨pointTag,l⟩

def build (v : World) (s : Seed) (n : Nonce) : Ticket (count N p) b k :=
  let xs := s.2.input
  let i := z.locate xs
  let l := z.offset i
  let pos := position pr round k l
  let plan := requests pr round z p
  let w := view pr (xs.take pos) plan v
  let src := initial (N := N) p (xs.take l) (back pr plan l w)
  ⟨s,n,src.1,fun j => w (slot p i j.succ),xs.take pos,w,
    view pr xs (point pos) v 0,WhirShiftBytes.evaluation pr round pos xs⟩

variable {u : World} {log : List Observation} {pre : Input} {state : State K}
    {word : Word b k} {msg : Fin k → WhirPublicRounds.Poly} {out : Record k}

theorem start (init : p.init pre (view pr pre p.prior u) = (word,state)) :
    initial (N := N) p pre (view pr pre (requests pr round z p) u) = (word,state) := by
  have eq : (fun j => view pr pre (requests pr round z p) u (Fin.natAdd (N*(k+1)) j)) =
      view pr pre p.prior u := by
    funext j
    have hs : requests pr round z p (Fin.natAdd (N*(k+1)) j) = p.prior j := by
      simp only [requests,Fin.append_right]
    exact congrArg (fun x => view pr pre (fun _ : Fin 1 => x) u 0) hs
  rw [initial,eq,init]


/-- Only the alphas of the selected block, the source word and the value
returned by the destination reader enter the attempted fold. -/
def Active {D : Type} (dst : Input → View (count N p) → D) (pre x : Input)
    (log : List Observation) (u : World) :=
  Visible pr x (requests pr round z p) log u ∨
    (Visible pr x (WhirAlphaPlan.plan pr round k 0 pre.length) log u ∧
     ∀ w, WhirHistoryView.Consistent log w →
       (p.init pre (view pr pre p.prior w)).1 = (p.init pre (view pr pre p.prior u)).1 ∧
       dst x (view pr x (requests pr round z p) w) =
         dst x (view pr x (requests pr round z p) u))

theorem alphaView (i : Fin N) (len : z.offset i = pre.length) (x : Input) (w : World) :
    (fun j => view pr x (requests pr round z p) w (slot p i j.succ)) =
      view pr x (WhirAlphaPlan.plan pr round k 0 pre.length) w := by
  funext j
  rw [← len]
  exact congrArg (fun req => view pr x (fun _ : Fin 1 => req) w 0)
    (slots pr round z p i j)

theorem project {D : Type} (dst : Input → View (count N p) → D)
    {x : Input} (small : pre <+: x) (idx : Fin N) (len : z.offset idx = pre.length)
    (init : p.init pre (view pr pre p.prior u) = (word,state))
    (good : u ∉ bad) {w : World} (hw : WhirHistoryView.Consistent log w)
    (h : Active pr round z p dst pre x log u) :
    let plan := requests pr round z p
    let v := view pr x plan w
    let actual := view pr x plan u
    (initial (N := N) p pre (back pr plan pre.length v)).1 = word ∧
    (fun j : Fin k => v (slot p idx j.succ)) = (fun j : Fin k => actual (slot p idx j.succ)) ∧
    dst x v = dst x actual := by
  intro plan v actual
  rcases h with full|⟨alpha,agree⟩
  · have same : v = actual := full w hw
    rw [same]
    refine ⟨?_,rfl,rfl⟩
    rw [show back pr plan pre.length actual = view pr pre plan u from prefix_view _ _ _ _ small good,
      start pr round z p init]
  · obtain ⟨source,root⟩ := agree w hw
    refine ⟨?_,?_,root⟩
    · have e := start pr round z p (pre := pre) (u := w)
        (word := (p.init pre (view pr pre p.prior w)).1)
        (state := (p.init pre (view pr pre p.prior w)).2) rfl
      rw [show back pr plan pre.length v = view pr pre plan w from prefix_view _ _ _ _ small hw.1,
        e,source,init]
    · exact (alphaView pr round z p idx len x w).trans
        ((alpha w hw).trans (alphaView pr round z p idx len x u).symm)

theorem sameAttempt {r : ℕ} (dst : Input → View r → Root d)
    (s : Seed) (n : Nonce) (src : Word b k) (a : Fin k → K) (x : Input)
    {v v' : View r} (z y : K) (eq : dst x v = dst x v') :
    WhirOodBinding.attempt dst (⟨s,n,src,a,x,v,z,y⟩ : Ticket r b k) =
      WhirOodBinding.attempt dst (⟨s,n,src,a,x,v',z,y⟩ : Ticket r b k) := by
  simp only [WhirOodBinding.attempt,eq]

theorem draws {sigma : K}
    (ok : Passed u log (execute pr round fuel k msg 0 pre sigma) out)
    (i : Fin N) (len : z.offset i = pre.length) {xs : Input}
    (top : post k out pre <+: xs) (good : u ∉ bad) :
    (fun j => view pr xs (requests pr round z p) u (slot p i j.succ)) = challenges out := by
  refine unique (requests := WhirAlphaPlan.plan pr round k 0 pre.length) ?_
    (WhirAlphaPlan.ready pr round fuel ok top)
  intro j
  rw [← len,← slots pr round z p i j]
  exact ready _ _ _ _ good _

variable {m : Message} {reply : Reply}

theorem details (ok : Passed u log (exchange pr round fuel b t g m pre) reply)
    (good : u ∉ bad) :
    let s := reply.queries.seed
    let x := key round m pre
    x <+: s.2.input ∧ WhirAttemptKey.Valid s ∧ s.2.profile = pr ∧
    WhirFirstTouch.Seen log s m.nonce ∧
    view pr s.2.input (point x.length) u 0 = reply.z ∧
    WhirShiftBytes.evaluation pr round x.length s.2.input = WhirMultiProof.extValue m.ood := by
  obtain ⟨pt,hp,rest⟩ := split ok
  obtain ⟨a,ha,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  have seen := WhirFirstTouch.seen ha
  have seed := (WhirProofRounds.drawn ha).1
  have sub : (afterPoint pr round m pt.1).input <+: a.seed.2.input := by
    rw [seed]
    exact WhirBlockAccess.bytes _ _ _ _
  have got := sampled pr fuel hp
  have lower : pt.1 <+: a.seed.2.input := (List.prefix_append _ _).trans sub
  refine ⟨(receipt got).2.trans lower,WhirAttemptKey.checked ha,?_,seen,?_,
    WhirShiftBytes.eval pr round _ m (receipt got).1 sub⟩
  · change a.seed.2.profile = pr
    rw [seed]
    rfl
  · have hit : Ready pr a.seed.2.input (point (key round m pre).length) u (fun _ => pt.2) :=
      fun _ => WhirGatePlan.from_record _ (record got rfl lower)
    exact congrFun (unique (ready _ _ _ _ good) hit) 0

variable {S A : Type} (step : S → OracleMachine.Command S A) (st : S) (q : ℕ) (t : ℕ)
    (stage : Stage k) (output : Output k)

def pick (_ : Fin (q+1)) (h : Log (S ⊕ A)) :=
  let pair := WhirAttemptReceipt.read step pr t (h.1,WhirCompletion.strip h.2)
  build pr round z p (replay h.2) pair.1 pair.2

def Known (dst : Input → View (count N p) → Root d) (pre : Input) (u : World) :=
  let seed := output.reply.queries.seed
  let x := key round stage.msg (after pre output)
  Available step st q t seed stage.msg.nonce u ∧
    ∀ᶠ m in Filter.atTop,
      let l := WhirCompletion.pool m u
      Active pr round z p dst pre x l u ∧ Visible pr seed.2.input (point x.length) l u

theorem sufficient {dst : Input → View (count N p) → Root d} {pre : Input}
    (good : u ∉ bad)
    (avail : Available step st q t output.reply.queries.seed stage.msg.nonce u) :
    Known pr round z p step st q t stage output dst pre u := by
  let x := key round stage.msg (after pre output)
  refine ⟨avail,?_⟩
  filter_upwards [WhirHistoryView.pooled pr x (requests pr round z p) good,
    WhirHistoryView.pooled pr output.reply.queries.seed.2.input (point x.length) good]
    with m full pt
  exact ⟨Or.inl full,pt⟩

theorem cover (geo : Geometry b k d t g) (ph : WhirDynamicPlan.Phase S A q b k d N)
    {opening : List ℕ → Check Unit}
    (ok : Passed u (history step q st u).2
      (roundProgram round fuel q (WhirDynamicPlan.edge pr round z geo ph) state pre stage opening) output)
    (good : u ∉ bad) (loc : Correct z pre)
    (init : ph.init pre (view pr pre ph.prior u) = (word,state))
    (known : Known pr round z ph.toBlock step st q t stage output ph.dst pre u) :
    let e := WhirDynamicPlan.edge pr round z geo ph
    let v := WhirViewMachine.ticketView round u e pre stage output
    coverage step st q ph.dst (pick pr round z ph.toBlock step q t) t
      (WhirProofLoop.chosen round q e pre stage output word v) u := by
  obtain ⟨xs,hx,rest⟩ := split ok
  obtain ⟨r,he,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  have work : Passed u (history step q st u).2
      (execute pr round fuel k stage.checks 0 pre state.sigma) xs := hx
  have exch : Passed u (history step q st u).2
      (exchange pr round fuel b t g stage.msg (post k xs pre)) r := he
  obtain ⟨sub,valid,profile,seen,pt,y⟩ := details pr round exch good
  obtain ⟨avail,vis⟩ := known
  let x := key round stage.msg (post k xs pre)
  have postSub : post k xs pre <+: x := List.prefix_append _ _
  have small := (WhirAlphaPlan.reads pr round fuel work).1.trans postSub
  obtain ⟨idx,len,sel⟩ := loc
  have chosen := sel _ (small.trans sub)
  have size : position pr round k (z.offset idx) = x.length := by
    simp only [x,key,List.length_append,TranscriptFrame.encode_length,List.length_ofFn,
      WhirSchedule.length pr round work,position,len]
  have alpha := draws pr round z ph.toBlock work idx len postSub good
  intro e v i before last
  obtain ⟨_,eq⟩ := WhirAttemptReceipt.read_eq step st q valid profile seen avail before last
  filter_upwards [vis] with m hview
  obtain ⟨visible,pointVis⟩ := hview
  have hv := replayed step st i t m good
  let w := replay (WhirCompletion.ticket step st i t m u).2
  obtain ⟨srcEq,alphaEq,rootEq⟩ := project pr round z ph.toBlock ph.dst small idx len init good hv visible
  have drawsEq := alphaEq.trans alpha
  have vz : view pr r.queries.seed.2.input (point x.length) w 0 = r.z :=
    (congrFun (pointVis w hv) 0).trans pt
  change WhirAttemptReceipt.read step pr t (WhirCompletion.full step st i t u) = (r.queries.seed,stage.msg.nonce) at eq
  rw [pick]
  rw [stripped,eq]
  change WhirOodBinding.attempt ph.dst (build pr round z ph.toBlock w r.queries.seed stage.msg.nonce) = _
  change x <+: r.queries.seed.2.input at sub
  change WhirShiftBytes.evaluation pr round x.length r.queries.seed.2.input = _ at y
  rw [len] at size
  simp only [build,chosen,size,vz,y,← List.prefix_iff_eq_take.mp sub,len,
    ← List.prefix_iff_eq_take.mp (small.trans sub)]
  rw [srcEq,drawsEq]
  exact sameAttempt ph.dst _ _ _ _ _ _ _ rootEq

end
noncomputable section
open WhirProofRounds (Final commit target attempt finish)
open WhirFoldTransfer (Attempt covered)
open WhirMultiProof (Cache extWord)
open WhirNonceOffsets (challengeSize)

def beforeSeed (xs : Input) :=
  xs.take (xs.length - challengeSize (utf8 "WHIR PoW seed v1") 32)

def polynomial (xs : Input) (j : ℕ) :=
  if h : j < 64 then WhirAuxWire.tailValues 64 (beforeSeed xs) ⟨j,h⟩ else 0

theorem coefficients (tr : Transcript) (u : World) (p : Final) :
    polynomial (WhirJointQueries.seedPhase (commit p tr) u).run.1.2.input = target p := by
  have sub : (commit p tr).input <+:
      (WhirJointQueries.seedPhase (commit p tr) u).run.1.2.input :=
    WhirBlockAccess.bytes _ _ _ _
  have pre : beforeSeed (WhirJointQueries.seedPhase (commit p tr) u).run.1.2.input =
      (commit p tr).input := by
    rw [beforeSeed,WhirJointQueries.seedPhase,WhirNonceOffsets.bytes,Nat.add_sub_cancel]
    exact (List.prefix_iff_eq_take.mp sub).symm
  have vals : WhirAuxWire.tailValues 64 (commit p tr).input =
      fun j => WhirMultiProof.extValue (p.poly j) :=
    WhirAuxWire.decode_tail tr.input (utf8 "WHIR final poly v1") (NativeUsizeMessage.encode 64) p.poly
  funext j
  rw [polynomial,pre,vals,target]

variable {S A : Type} {N : ℕ} (pr : Digest) (z : Locator N) (p : Block 13 1)
    (step : S → OracleMachine.Command S A) (st : S) (q : ℕ)

def finalBuild (v : World) (s : Seed) (n : Nonce) : Attempt 13 1 :=
  let xs := s.2.input
  let i := z.locate xs
  let l := z.offset i
  let pos := WhirSchedule.finish pr 3 1 0 l
  let plan := requests pr 3 z p
  let w := view pr (xs.take pos) plan v
  let src := initial (N := N) p (xs.take l) (back pr plan l w)
  ⟨s,n,src.1,fun j => w (slot p i j.succ),polynomial xs⟩

def finalPick (_ : Fin (q+1)) (h : Log (S ⊕ A)) :=
  let pair := WhirAttemptReceipt.read step pr 34 (h.1,WhirCompletion.strip h.2)
  finalBuild pr z p (replay h.2) pair.1 pair.2

def KnownLast (pre : Input) (tr : Transcript) (proof : Final) (u : World) :=
  let seed := (WhirJointQueries.seedPhase (commit proof tr) u).run.1
  Available step st q 34 seed proof.nonce u ∧
    ∀ᶠ m in Filter.atTop,
      Active pr 3 z p (fun _ _ => ()) pre tr.input (WhirCompletion.pool m u) u

theorem sufficient_last {pre : Input} {tr : Transcript} {proof : Final} {u : World}
    (good : u ∉ bad)
    (avail : Available step st q 34 (WhirJointQueries.seedPhase (commit proof tr) u).run.1
      proof.nonce u) :
    KnownLast pr z p step st q pre tr proof u := by
  refine ⟨avail,?_⟩
  filter_upwards [WhirHistoryView.pooled pr tr.input (requests pr 3 z p) good] with m full
  exact Or.inl full

def FinalInfo (pre xs : Input) (seed : Seed) (n : Nonce) (u : World) :=
  Available step st q 34 seed n u ∧
    ∀ᶠ m in Filter.atTop,
      Active pr 3 z p (fun _ _ => ()) pre xs (WhirCompletion.pool m u) u

theorem finalInfo {u : World} {fuel : ℕ} {pre : Input} {state : State K}
    {msg : Fin 1 → WhirPublicRounds.Poly} {out : Record 1} {proof : Final}
    {word : Word 13 1} (seed : Seed)
    (good : u ∉ bad) (loc : Correct z pre)
    (init : p.init pre (view pr pre p.prior u) = (word,state))
    (work : Passed u (history step q st u).2 (execute pr 3 fuel 1 msg 0 pre state.sigma) out)
    (valid : WhirAttemptKey.Valid seed) (profile : seed.2.profile = pr)
    (seen : WhirFirstTouch.Seen (history step q st u).2 seed proof.nonce)
    (sub : post 1 out pre <+: seed.2.input)
    (poly : polynomial seed.2.input = target proof)
    (known : FinalInfo pr z p step st q pre (post 1 out pre) seed proof.nonce u) :
    covered step st q (finalPick pr z p step q) 34
      ⟨seed,proof.nonce,word,challenges out,target proof⟩ u := by
  obtain ⟨idx,len,sel⟩ := loc
  have small := (WhirAlphaPlan.reads pr 3 fuel work).1
  have chosen := sel _ (small.trans sub)
  have alpha := draws pr 3 z p work idx len (List.prefix_refl _) good
  obtain ⟨avail,vis⟩ := known
  intro i before last
  obtain ⟨_,eq⟩ := WhirAttemptReceipt.read_eq step st q valid profile seen avail before last
  filter_upwards [vis] with m hview
  have hv := replayed step st i 34 m good
  let w := replay (WhirCompletion.ticket step st i 34 m u).2
  obtain ⟨srcEq,alphaEq,_⟩ := project pr 3 z p (fun _ _ => ()) small idx len init good hv hview
  have drawsEq := alphaEq.trans alpha
  change WhirAttemptReceipt.read step pr 34 (WhirCompletion.full step st i 34 u) = (seed,proof.nonce) at eq
  rw [finalPick]
  rw [stripped,eq]
  change finalBuild pr z p w seed proof.nonce = _
  simp only [finalBuild,chosen,len,← WhirSchedule.length pr 3 work,
    ← List.prefix_iff_eq_take.mp sub,← List.prefix_iff_eq_take.mp (small.trans sub),
    poly]
  rw [srcEq,drawsEq]

theorem terminal {u : World} {fuel g : ℕ} {pre : Input} {state : State K}
    {msg : Fin 1 → WhirPublicRounds.Poly} {out : Record 1} {proof : Final}
    {ctx root : Digest} {frozen : Cache} {omega sigma : K} {weight : ℕ → K} {result : Unit}
    (good : u ∉ bad) (loc : Correct z pre)
    (init : p.init pre (view pr pre p.prior u) = (extWord ctx 3 frozen root 13 1,state))
    (work : Passed u (history step q st u).2 (execute pr 3 fuel 1 msg 0 pre state.sigma) out)
    (done : Passed u (history step q st u).2
      (finish ⟨post 1 out pre,pr⟩ proof ctx root g omega (challenges out) weight sigma) result)
    (known : KnownLast pr z p step st q pre ⟨post 1 out pre,pr⟩ proof u) :
    covered step st q (finalPick pr z p step q) 34
      (attempt u ⟨post 1 out pre,pr⟩ proof ctx root frozen (challenges out)) u := by
  let tr : Transcript := ⟨post 1 out pre,pr⟩
  let seed := (WhirJointQueries.seedPhase (commit proof tr) u).run.1
  obtain ⟨a,ha,_⟩ := split done
  have seen := WhirFirstTouch.seen ha
  rw [(WhirProofRounds.drawn ha).1] at seen
  have valid : WhirAttemptKey.Valid seed := WhirAttemptKey.valid _ _
  have profile : seed.2.profile = pr := rfl
  have sub : post 1 out pre <+: seed.2.input :=
    (List.prefix_append _ _).trans (WhirBlockAccess.bytes (commit proof tr) _ _ _)
  exact finalInfo pr z p step st q (proof := proof) seed good loc init work valid profile seen
    sub (coefficients tr u proof) known

end
end FormalProof4FHE.HasteBoots.WhirTicketReplay

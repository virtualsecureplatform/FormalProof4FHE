module
public import FormalProof4FHE.HasteBoots.WhirActiveSchedule
public import FormalProof4FHE.HasteBoots.WhirSeedCut

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirOrderedSchedule
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirMultiProof (Cache targets)
open WhirDigestReads (On)
open WhirProofRounds (key commit draw Queries exchange afterPoint)
open WhirProofLoop (Stage Output after Proof execute post roundProgram)
open WhirGoldFour (K)
open WhirForkPath (Public)
open WhirHistorySchedule (schedule)
open WhirContinuation (Trace endInput)
open WhirMerkleCache (cache)
open WhirSharedMachine (history shared)
open WhirAttemptReceipt (Available Current)
open WhirHistoryView (Recorded)
open WhirScalarEvidence (Evidence)
open WhirActiveSchedule (Inputs readers eta Live)
open WhirForkExecution (Check Passed next sampled returned)
open WhirJointQueries (Seed Nonce seedPhase)
noncomputable section

variable {A B S R : Type} {u : World} {log pre : List Observation}

def events (w : World) (p : Check A) := (OracleProgram.run p (shared w)).run.2

def Segment (w : World) (log pre : List Observation) (p : Check A) (a : A) :=
  (OracleProgram.run p (shared w)).run.1 = some a ∧ pre ++ events w p <+: log

theorem split {p : Check A} {f : A → Check B} {b : B}
    (h : Segment u log pre (next p f) b) :
    ∃ a, Segment u log pre p a ∧ Segment u log (pre ++ events u p) (f a) b := by
  simp only [Segment,events,next,OracleProgram.run_bind,ObservationReplay.run_bind] at h
  cases eq : (OracleProgram.run p (shared u)).run.1 with
  | none =>
    rw [eq] at h
    have no : (none : Option B) = some b := h.1
    contradiction
  | some a =>
    rw [eq,← List.append_assoc] at h
    exact ⟨a,⟨eq,(List.prefix_append _ _).trans h.2⟩,h⟩

theorem passed {p : Check A} {a : A} (h : Segment u log pre p a)
    {l : List Observation} (sub : pre ++ events u p <+: l) : Passed u l p a :=
  ⟨h.1,(List.sublist_append_right _ _).trans sub.sublist⟩

theorem pure {a b : A} (h : Segment u log pre (.pure (some a)) b) : a = b :=
  Option.some.inj h.1

variable {g k j b d t q fuel round : ℕ}
    (step : S → OracleMachine.Command S R) (start : S)

/-- Only the prefix up to a matching seed response must be fresh.
The machine can contain arbitrary unrelated requests. -/
def Order (w : World) (log : List Observation) (t : ℕ) (s : Seed) (n : Nonce) :=
  ∀ pre tr g b, (seedPhase tr w).run.1 = s →
    pre ++ events w (draw tr n g b t) <+: log →
      WhirSeedCut.Clean t s n (pre ++ (seedPhase tr w).run.2)

theorem before {tr : Transcript} {a : Queries} {n : Nonce}
    (h : Segment u (history step q start u).2 pre (draw tr n g b t) a)
    (order : Order u (history step q start u).2 t a.seed n) :
    Available step start q t a.seed n u ∧
    ∀ i, Current step start q t a.seed n u i → pre <+: (history step i start u).2 := by
  have ok := passed h h.2
  exact WhirSeedCut.ordered step start ok h.2
    (order pre tr g b (WhirProofRounds.drawn ok).1.symm h.2)

open WhirAlphaPlan (plan)
open WhirSharedSumcheck (alphaTag State)
open WhirProofLoop (Record)
open WhirOodBinding (Edge)

theorem tag (pr : Digest) (r j l : ℕ) :
    ∀ i, (plan pr r k j l i).tag = alphaTag := by
  induction k generalizing j l with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · simp [plan]
    · simp only [plan,Fin.cons_succ]
      exact ih _ _ a

theorem alphas {pr : Digest} {msg : Fin k → WhirPublicRounds.Poly}
    {xs x : Input} {sigma : K} {out : Record k}
    (h : Passed u log (execute pr round fuel k msg 0 xs sigma) out)
    (top : post k out xs <+: x) : Recorded pr x (plan pr round k 0 xs.length) log u := by
  intro i _
  obtain ⟨post',hit⟩ := ((WhirAlphaPlan.reads pr round fuel h).2 x top i).2
  rw [tag]
  exact ⟨post',_,hit⟩

theorem live {e : Edge S R q b k d t g} {state : State K} {xs : Input}
    {stage : Stage k} {out : Output k} {opening : List ℕ → Check Unit}
    (h : Segment u (history step q start u).2 pre
      (roundProgram round fuel q e state xs stage opening) out)
    (order : Order u (history step q start u).2 t out.reply.queries.seed stage.msg.nonce)
    {extra : List Observation → Prop} (prior : ∀ l, pre <+: l → extra l) :
    Live e.profile step q start u round t stage out xs extra := by
  obtain ⟨rec',hr,rest⟩ := split h
  obtain ⟨rep,he,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := pure ret
  obtain ⟨pt,hp,rest⟩ := split he
  obtain ⟨a,ha,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := pure ret
  obtain ⟨avail,sub⟩ := before step start ha order
  refine ⟨avail,?_⟩
  intro i cur
  have point := sub i cur
  have sums := (List.prefix_append _ _).trans point
  refine ⟨Or.inl (alphas (passed hr sums) (List.prefix_append _ _)),?_,
    prior _ ((List.prefix_append _ _).trans sums)⟩
  left
  intro j _
  have done := sampled e.profile fuel (passed hp point)
  have lower : pt.1 <+: a.seed.2.input := by
    rw [(WhirProofRounds.drawn (passed ha ha.2)).1]
    exact (List.prefix_append _ _).trans (WhirBlockAccess.bytes (afterPoint e.profile round stage.msg pt.1) _ _ _)
  obtain ⟨post',hit⟩ := (WhirGateLoop.record done rfl lower).2
  exact ⟨post',_,hit⟩

variable {n m : ℕ} [NeZero k] (pr : Digest) (pub : Public n m k)
open WhirForkVerifier (Wire verify pipeline)

theorem etaSeen {a : WhirAuxFork.Parent} {p : Wire k} {o : WhirForkVerifier.Output k}
    (ok : Passed u log (verify pr pub a p fuel) o)
    (len : o.post.length = WhirNonceOffsets.initial pr pub) :
    Recorded pr o.post (eta pr pub) log u := by
  obtain ⟨_,_,h⟩ := WhirForkExecution.split ok
  obtain ⟨_,_,h⟩ := WhirForkExecution.split h
  obtain ⟨_,_,h⟩ := WhirForkExecution.split h
  obtain ⟨_,_,h⟩ := WhirForkExecution.split h
  obtain ⟨_,_,h⟩ := WhirForkExecution.split h
  obtain ⟨_,_,h⟩ := WhirForkExecution.split h
  obtain ⟨v,hv,h⟩ := WhirForkExecution.split h
  obtain rfl := returned h
  have done := sampled pr fuel hv
  intro j _
  have size := (WhirGateLoop.receipt done).1
  change v.1.length = _ at len
  rw [len] at size
  obtain ⟨post',hit⟩ := (WhirGateLoop.record (pos := WhirInitialReplay.offset pr pub)
    done (by unfold WhirInitialReplay.offset; omega) (List.prefix_refl _)).2
  exact ⟨post',_,hit⟩

theorem complete (q : ℕ) (p : Check A) (w : World) (x : A)
    (done : (history OracleProgramMachine.step q p w).1 = .inr (some x)) :
    Segment w (history OracleProgramMachine.step q p w).2 [] p x := by
  rw [history,OracleProgramMachine.take_program] at done ⊢
  have eq := congrArg (fun p => (OracleProgram.run p (shared w)).run)
    (NativeProgramPrefix.take_resume q p)
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,done] at eq
  simp only [NativeProgramPrefix.resume,OracleProgram.run,CanonicalTranscriptSampler.run_pure,
    List.append_nil] at eq
  rw [Segment,events,← eq,List.nil_append]
  exact ⟨rfl,List.prefix_refl _⟩

theorem tail {a : WhirAuxFork.Parent} {p : Wire k} {o : WhirForkVerifier.Output k}
    {init : Check (WhirAuxFork.Parent × Wire k)}
    {after : WhirAuxFork.Parent → Wire k → WhirForkVerifier.Output k → Check Unit}
    (done : (history OracleProgramMachine.step q (pipeline pr pub init fuel after) u).1 =
      .inr (some (a,p,o))) :
    let l := (history OracleProgramMachine.step q (pipeline pr pub init fuel after) u).2
    ∃ pre, Segment u l pre (after a p o) () ∧
      ∀ xs, pre <+: xs → Recorded pr o.post (eta pr pub) xs u := by
  obtain ⟨⟨v,y⟩,_,rest⟩ := split (complete q _ u _ done)
  obtain ⟨res,mid,rest⟩ := split rest
  obtain ⟨⟨⟩,last,ret⟩ := split rest
  have eq : (v,y,res) = (a,p,o) := pure ret
  obtain ⟨rfl,rfl,rfl⟩ := (show v = a ∧ y = p ∧ res = o from by simpa only [Prod.mk.injEq] using eq)
  refine ⟨_,last,?_⟩
  intro xs sub
  exact etaSeen pr pub (passed mid sub)
    (WhirNonceOffsets.start pr pub OracleProgramMachine.step _ q (passed mid mid.2))

variable (a : Inputs g) (xs : Input) (p : Proof)

/-- Each round can use ordinary verifier order or an earlier history that
already determines the attempt. The choice is independent across rounds. -/
def Timing (q : ℕ) (w : World) (tr : Trace) :=
  let x := tr.first
  let y := tr.second
  let z := tr.third
  let log := (history step q start w).2
  let endTr := endInput pr z tr.last
  let seed := (seedPhase (commit p.final endTr) w).run.1
  (Order w log 106 x.reply.queries.seed p.initial.msg.nonce ∨
    Available step start q 106 x.reply.queries.seed p.initial.msg.nonce w) ∧
  (Order w log 78 y.reply.queries.seed p.second.msg.nonce ∨
    Available step start q 78 y.reply.queries.seed p.second.msg.nonce w) ∧
  (Order w log 47 z.reply.queries.seed p.third.msg.nonce ∨
    Available step start q 47 z.reply.queries.seed p.third.msg.nonce w) ∧
  (Order w log 34 seed p.final.nonce ∨
    Available step start q 34 seed p.final.nonce w)

def Steps (q : ℕ) (w : World) (tr : Trace) :=
  let x := tr.first
  let y := tr.second
  let z := tr.third
  let frozen := cache step start q w
  WhirDecodedReader.Extension pub.ctx 1 frozen (a.first (key 0 p.initial.msg (after xs x)))
    p.initial.msg.nextRoot 13 3 ∧
  WhirDecodedReader.Extension pub.ctx 2 frozen (a.second (key 1 p.second.msg (after x.reply.post y)))
    p.second.msg.nextRoot 12 3 ∧
  WhirDecodedReader.Extension pub.ctx 3 frozen (a.third (key 2 p.third.msg (after y.reply.post z)))
    p.third.msg.nextRoot 13 1 ∧
  Timing step start pr p q w tr

open WhirDynamicSchedule (build Schedule)
omit [NeZero k] in
theorem recover (l : ℕ) (sc : Schedule S R q g)
    (inst : WhirSharedPath.Instance) (data : WhirBatchBridge.Data) (beta e : K)
    (tab : WhirGroupSlots.Table) {tr : Trace}
    (h : Segment u (history step q start u).2 pre
      (WhirContinuation.program (WhirFinalPath.Setup.build q (build pr l sc))
        fuel inst data beta e xs p tab) tr)
    (prior : ∀ obs, pre <+: obs → Recorded pr xs (eta pr pub) obs u)
    (seen : Steps step start pr pub a xs p q u tr) :
    WhirActiveSchedule.Steps a pr pub step q xs p start u tr := by
  obtain ⟨x,hx,rest⟩ := split h
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨z,hz,rest⟩ := split rest
  obtain ⟨last,hl,rest⟩ := split rest
  obtain ⟨_,finish,ret⟩ := split rest
  obtain rfl := pure ret
  obtain ⟨cx,cy,cz,ox,oy,oz,ol⟩ := seen
  refine ⟨cx,ox.elim (fun h => (live step start hx h (extra := fun l => Recorded pr xs (eta pr pub) l u) prior).1) id,
    cy,oy.elim (fun h => (live step start hy h (extra := fun _ => True) (fun _ _ => True.intro)).1) id,
    cz,oz.elim (fun h => (live step start hz h (extra := fun _ => True) (fun _ _ => True.intro)).1) id,?_⟩
  rcases ol with ol|early
  case inr => exact early
  obtain ⟨ans,ha,_⟩ := split finish
  have eq := (WhirProofRounds.drawn (passed ha ha.2)).1
  have order : Order u (history step q start u).2 34 ans.seed p.final.nonce := by
    rw [eq]
    exact ol
  have av := (before step start ha order).1
  rw [eq] at av
  exact av

end
noncomputable section
open MeasureTheory
open WhirTotalView (view)
open WhirMerkleCache (cache)
open WhirInitialReplay (prior)
open WhirDigestReads (On)
open WhirFirstReader (required)
open WhirDynamicSchedule (build)
open WhirSharedMachine (shared)
open WhirTotalView (bad)
open WhirLiftFreeze (Source cost Result)
open WhirLookupRegistration (Setup)
variable {br ks : Setup} {n m k gl gr rl rr h t b f : ℕ}
open WhirLiftTerminal (Stage jobs Sound)

open InputIndexedOracle NativeTranscript
open WhirTerminalMachine (Link design Seen)
open WhirGkrLink (Checked)
open WhirGkrCircuit (registered Verified)
open WhirGkrTerminal (Valid)
open WhirLookupRegistration (Prelude)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirForkExecution (Check split)
open WhirMultiplicity (prepare publicData circuit)
open WhirForkVerifier (Machine Wire Output pipeline stage inst)
open WhirGateLayout (terminal)
open WhirGateCubic (Correct)
open WhirGateLoop (result)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (pack)
open WhirCacheAgreement (oldAt)
open WhirEtaBase (Extraction cross)
open WhirDeltaGroups (Separated)

variable {index g : ℕ} (pr : Digest) (fuel attempts : ℕ) (mode : Prelude br ks index k)
    (stages : WhirAuxFork.Parent → WhirLiftTerminal.Stage br ks n m k)
variable (ctx : Digest)
variable [NeZero k] (q : ℕ)
theorem machine (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f)
    (link : Link pr fuel attempts mode (jobs stages))
    (r : Inputs g) (hq : q ≤ 2^128) :
    let l := WhirNonceOffsets.initial pr (publicData ctx (registered (design (jobs stages))))
    let sc := schedule (readers k r) pr (publicData ctx (registered (design (jobs stages)))) l
      (@OracleProgramMachine.step (Option (WhirForkVerifier.Result k))) q
    let cfg := build pr l sc
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) +
        WhirGkrBooks.risk q (LiftWhirAndGkr.bjListSize b f) (LiftWhirAndGkr.bjListSize b f) +
        (cost q gl b + cost q gr b) + WhirFirstCache.cost q ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : WhirForkVerifier.Output k),
        let pub := publicData ctx (registered (design (jobs stages)))
        let after := fun a p (o : WhirForkVerifier.Output k) =>
          let data := stage pub a p o.batch o.lin o.fold
          WhirContinuation.check (WhirFinalPath.Setup.build q cfg) fuel (inst pub a p data o.beta)
            data o.beta o.eta o.post p.proof o.table
        let prog := pipeline pr pub (WhirMultiplicity.prepare (registered (design (jobs stages))) (WhirLookupRegistration.before pr fuel attempts br ks mode)) fuel after
        let machineStep := @OracleProgramMachine.step (Option (WhirForkVerifier.Result k))
        (history machineStep q prog w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep prog q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (registered (design (jobs stages)) a)
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        (WhirDecodedReader.Base pr o.preEta a i old (cache machineStep prog q w) o.eta →
          WhirDecodedReader.Base pr o.preEta a i old
            (r.initial o.preEta) o.eta) →
        (∀ tr, (OracleProgram.run (WhirContinuation.program aux fuel i d o.beta o.eta o.post
          p.proof o.table) (shared w)).run.1 = some tr →
          Steps machineStep prog pr pub r o.post p.proof q w tr) →
        Seen pr fuel w (history machineStep q prog w).2 (jobs stages a) ∧
        Checked pr fuel attempts w (history machineStep q prog w).2 (design (jobs stages) a).left ∧
        Checked pr fuel attempts w (history machineStep q prog w).2 (design (jobs stages) a).right ∧
        (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
        ∃ e : Extraction (P.frame aux.first.toConfig),
          (cross e P.weights P.sent).actual = P.sent ∧
          ((terminal c (result o.batch)).bind (e.base 0) (e.base 3)).Consistent ∧
          (∀ j, (c.equations j).value (e.base 0) (e.base 3) = 0) ∧
          Correct c (e.base 0) (e.base 3) ∧
          Separated (registered (design (jobs stages)) a).br 1 (e.base 0) (e.base 1) ∧
          Separated (registered (design (jobs stages)) a).ks 2 (e.base 0) (e.base 2) ∧
          Verified (design (jobs stages) a) (e.base 0) (e.base 1) (e.base 2) ∧
          Valid (design (jobs stages) a).left (jobs stages a).layout.left.data (e.base 0) ∧
          Valid (design (jobs stages) a).right (jobs stages a).layout.right.data (e.base 0) ∧
          Sound (stages a) (e.base 0) ∧
          Result left pr machineStep prog q index w i.commitments _ _
            (stages a).left (e.base 0) (e.base 1) ∧
          Result right pr machineStep prog q index w i.commitments _ _
            (stages a).right (e.base 0) (e.base 2) := by
  obtain ⟨exc,sz,h⟩ := WhirActiveSchedule.machine pr fuel attempts mode stages ctx q
    left right link r hq
  refine ⟨exc,sz,?_⟩
  intro w out a p o pub after prog machineStep done old d i c aux P seen tracked
  apply h w out a p o done seen
  intro tr ok
  obtain ⟨pre,run,prior⟩ := tail pr pub (after := after) done
  obtain ⟨actual,segment,_⟩ := split run
  have eq := Option.some.inj (segment.1.symm.trans ok)
  subst actual
  let l := WhirNonceOffsets.initial pr pub
  exact recover machineStep prog pr pub r o.post p.proof l
    (schedule (readers k r) pr pub l machineStep q) i d o.beta o.eta o.table
    segment prior (tracked tr ok)

end
end FormalProof4FHE.HasteBoots.WhirOrderedSchedule
